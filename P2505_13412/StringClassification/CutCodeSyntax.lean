import P2505_13412.StringWordCore

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

structure CutTree (k V : Type) [Field k] [AddCommGroup V] [Module k V] where
  lo : List Bool → Submodule k V
  hi : List Bool → Submodule k V
  lo_nil : lo [] = ⊥
  hi_nil : hi [] = ⊤
  ordered : ∀ w, lo w ≤ hi w
  left_lo : ∀ w, lo (w ++ [false]) = lo w
  right_hi : ∀ w, hi (w ++ [true]) = hi w
  gap : ∀ w, hi (w ++ [false]) ≤ lo (w ++ [true])

def CutTree.route {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T : CutTree k V) (b : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => T.route b n ++ [b n]

theorem CutTree.child_lo {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T : CutTree k V) (w : List Bool) (b : Bool) : T.lo w ≤ T.lo (w ++ [b]) := by
  cases b
  · rw [T.left_lo]
  · rw [← T.left_lo w]
    exact (T.ordered _).trans (T.gap w)

theorem CutTree.child_hi {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T : CutTree k V) (w : List Bool) (b : Bool) : T.hi (w ++ [b]) ≤ T.hi w := by
  cases b
  · rw [← T.right_hi w]
    exact (T.gap w).trans (T.ordered _)
  · rw [T.right_hi]

theorem CutTree.covers {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (T : CutTree k V) (S : Set V) (hS : S.Nonempty) (hz : (0 : V) ∉ S) :
    (∃ w : List Bool, (S ∩ (T.lo (w ++ [true]) : Set V)).Nonempty ∧
      Disjoint S (T.hi (w ++ [false]) : Set V)) ∨
    (∃ b : ℕ → Bool, (S ∩ (((⨅ n, T.hi (T.route b n)) : Submodule k V) : Set V)).Nonempty ∧
      Disjoint S (((⨆ n, T.lo (T.route b n)) : Submodule k V) : Set V)) := by
  classical
  by_cases hstop : ∃ w : List Bool, (S ∩ (T.lo (w ++ [true]) : Set V)).Nonempty ∧
      Disjoint S (T.hi (w ++ [false]) : Set V)
  · exact Or.inl hstop
  right
  let hits (L : Submodule k V) : Prop := (S ∩ (L : Set V)).Nonempty
  let path : ℕ → List Bool := fun n => Nat.rec []
    (fun _ w => w ++ [if hits (T.hi (w ++ [false])) then false else true]) n
  let b (n : ℕ) : Bool := if hits (T.hi (path n ++ [false])) then false else true
  have path_route : ∀ n, T.route b n = path n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => change T.route b n ++ [b n] = path n ++ [b n]; rw [ih]
  have path_miss : ∀ n, Disjoint S (T.lo (path n) : Set V) := by
    intro n
    induction n with
    | zero =>
      change Disjoint S (T.lo [] : Set V)
      rw [T.lo_nil]
      exact Set.disjoint_left.mpr fun x hx hy => hz ((Submodule.mem_bot (R := k)).mp hy ▸ hx)
    | succ n ih =>
      change Disjoint S (T.lo (path n ++ [b n]) : Set V)
      by_cases hl : hits (T.hi (path n ++ [false]))
      · rw [show b n = false from if_pos hl, T.left_lo]
        exact ih
      · rw [show b n = true from if_neg hl]
        apply Set.disjoint_left.mpr
        intro x hx hy
        apply hstop
        refine ⟨path n, ⟨x, hx, hy⟩, Set.disjoint_left.mpr ?_⟩
        exact fun y hyS hyL => hl ⟨y, hyS, hyL⟩
  have path_hit : ∀ n, hits (T.hi (path n)) := by
    intro n
    induction n with
    | zero =>
      change hits (T.hi [])
      rw [T.hi_nil]
      obtain ⟨x, hx⟩ := hS
      exact ⟨x, hx, Submodule.mem_top⟩
    | succ n ih =>
      change hits (T.hi (path n ++ [b n]))
      by_cases hl : hits (T.hi (path n ++ [false]))
      · rwa [show b n = false from if_pos hl]
      · rw [show b n = true from if_neg hl, T.right_hi]
        exact ih
  have anti_hi : Antitone (fun n => T.hi (path n)) := antitone_nat_of_succ_le fun n =>
    T.child_hi (path n) (b n)
  have mono_lo : Monotone (fun n => T.lo (path n)) := monotone_nat_of_le_succ fun n =>
    T.child_lo (path n) (b n)
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (R := k) (M := V) ⟨_, anti_hi⟩
  obtain ⟨L, hL⟩ := (monotone_stabilizes_iff_noetherian (R := k) (M := V)).mpr
    inferInstance ⟨_, mono_lo⟩
  refine ⟨b, ?_, ?_⟩
  · obtain ⟨x, hx, hxN⟩ := path_hit N
    refine ⟨x, hx, (Submodule.mem_iInf _).mpr fun n => ?_⟩
    rw [path_route]
    by_cases h : N ≤ n
    · have e : T.hi (path N) = T.hi (path n) := hN n h
      rwa [← e]
    · exact anti_hi (le_of_lt (lt_of_not_ge h)) hxN
  · apply Set.disjoint_left.mpr
    intro x hx hx'
    apply Set.disjoint_left.mp (path_miss L) hx
    have hle : (⨆ n, T.lo (T.route b n)) ≤ T.lo (path L) := by
      apply iSup_le
      intro n
      rw [path_route]
      by_cases h : L ≤ n
      · have e : T.lo (path L) = T.lo (path n) := hL n h
        rw [← e]
      · exact mono_lo (le_of_lt (lt_of_not_ge h))
    exact hle hx'

structure BranchSystem (k S : Type) [Field k] where
  V : S → Type
  group (s : S) : AddCommGroup (V s)
  module (s : S) : @Module k (V s) _ (group s).toAddCommMonoid

attribute [local instance] BranchSystem.group BranchSystem.module

structure Branches {k S : Type} [Field k] (D : BranchSystem k S) where
  next : S → Bool → S
  pull (s : S) (b : Bool) : Submodule k (D.V (next s b)) →o Submodule k (D.V s)
  low_bot (s : S) : pull s false ⊥ = ⊥
  high_top (s : S) : pull s true ⊤ = ⊤
  mid (s : S) : pull s false ⊤ ≤ pull s true ⊥

structure Branches.Cursor {k S : Type} [Field k] {D : BranchSystem k S}
    (root : S) where
  state : S
  pull : Submodule k (D.V state) →o Submodule k (D.V root)

def Branches.Cursor.advance {k S : Type} [Field k] {D : BranchSystem k S}
    (B : Branches D) {root : S} (C : Branches.Cursor (D := D) root) (b : Bool) :
    Branches.Cursor (D := D) root :=
  ⟨B.next C.state b, C.pull.comp (B.pull C.state b)⟩

def Branches.walk {k S : Type} [Field k] {D : BranchSystem k S}
    (B : Branches D) (root : S) (w : List Bool) : Branches.Cursor (D := D) root :=
  w.foldl (Branches.Cursor.advance B) ⟨root, OrderHom.id⟩

theorem Branches.walk_append {k S : Type} [Field k] {D : BranchSystem k S}
    (B : Branches D) (root : S) (w : List Bool) (b : Bool) :
    B.walk root (w ++ [b]) = (B.walk root w).advance B b := by
  simp [Branches.walk, List.foldl_append]

def Branches.toCutTree {k S : Type} [Field k] {D : BranchSystem k S}
    (B : Branches D) (root : S) : CutTree k (D.V root) where
  lo w := (B.walk root w).pull ⊥
  hi w := (B.walk root w).pull ⊤
  lo_nil := rfl
  hi_nil := rfl
  ordered w := (B.walk root w).pull.monotone bot_le
  left_lo w := by
    rw [B.walk_append]
    change (B.walk root w).pull (B.pull _ false ⊥) = _
    rw [B.low_bot]
  right_hi w := by
    rw [B.walk_append]
    change (B.walk root w).pull (B.pull _ true ⊤) = _
    rw [B.high_top]
  gap w := by
    rw [B.walk_append, B.walk_append]
    exact (B.walk root w).pull.monotone (B.mid _)

private theorem CutTree.mid_not_disjoint_if_closed {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] (T : CutTree k V) (S : Set V) {w : List Bool} (he : T.hi w = T.lo w)
    (h : (S ∩ (T.lo (w ++ [true]) : Set V)).Nonempty) :
    ¬ Disjoint S (T.hi (w ++ [false]) : Set V) := by
  obtain ⟨x, hx, hxl⟩ := h
  have heq : T.lo (w ++ [true]) ≤ T.hi (w ++ [false]) := by
    have hlow : T.lo (w ++ [true]) ≤ T.hi w := by
      rw [← T.right_hi w]
      exact T.ordered _
    have hhi : T.lo w ≤ T.hi (w ++ [false]) := by
      rw [← T.left_lo w]
      exact T.ordered _
    exact hlow.trans (he.le.trans hhi)
  exact fun hd => Set.disjoint_left.mp hd hx (heq hxl)

private theorem CutTree.infinite_not_disjoint_if_closed {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] (T : CutTree k V) (S : Set V) {b : ℕ → Bool} (n : ℕ)
    (he : T.hi (T.route b n) = T.lo (T.route b n))
    (h : (S ∩ (((⨅ m, T.hi (T.route b m)) : Submodule k V) : Set V)).Nonempty) :
    ¬ Disjoint S (((⨆ m, T.lo (T.route b m)) : Submodule k V) : Set V) := by
  obtain ⟨x, hx, hxl⟩ := h
  have hle : (⨅ m, T.hi (T.route b m)) ≤ ⨆ m, T.lo (T.route b m) := calc
    _ ≤ T.hi (T.route b n) := iInf_le _ n
    _ = T.lo (T.route b n) := he
    _ ≤ _ := le_iSup (fun m => T.lo (T.route b m)) n
  exact fun hd => Set.disjoint_left.mp hd hx (hle hxl)

end P2505_13412.BoundQuiver

open CategoryTheory
open scoped Classical

namespace P2505_13412.BoundQuiver

private theorem bool_embedding_of_card_le_two {A : Type} [Finite A] (hA : Nat.card A ≤ 2) :
    ∃ f : A → Bool, Function.Injective f := by
  letI := Fintype.ofFinite A
  have h : Fintype.card A ≤ Fintype.card Bool := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_bool]
    exact hA
  obtain ⟨f⟩ := (Function.Embedding.nonempty_of_card_le h)
  exact ⟨f, f.injective⟩

private theorem matched_bool_embeddings {A B : Type} [Finite A] [Finite B]
    (hA : Nat.card A ≤ 2) (hB : Nat.card B ≤ 2) (R : A → B → Prop)
    (hL : ∀ a b c, R a b → R a c → b = c)
    (hR : ∀ a b c, R a c → R b c → a = b) :
    ∃ (f : A → Bool) (g : B → Bool), Function.Injective f ∧ Function.Injective g ∧
      ∀ a b, R a b → f a ≠ g b := by
  classical
  obtain ⟨f, hf⟩ := bool_embedding_of_card_le_two hA
  obtain ⟨g, hg⟩ := bool_embedding_of_card_le_two hB
  by_cases h : ∃ a b, R a b
  · obtain ⟨a₀, b₀, h₀⟩ := h
    let g' : B → Bool := if f a₀ = g b₀ then fun b => !(g b) else g
    have hg' : Function.Injective g' := by
      intro b c h
      unfold g' at h
      split at h
      · exact hg (Bool.not_injective h)
      · exact hg h
    have hne : f a₀ ≠ g' b₀ := by
      unfold g'
      split
      · rename_i he
        rw [he]
        change g b₀ ≠ !(g b₀)
        cases g b₀ <;> decide
      · assumption
    refine ⟨f, g', hf, hg', fun a b hab => ?_⟩
    by_cases ha : a = a₀
    · subst a
      rw [hL a₀ b b₀ hab h₀]
      exact hne
    · have hb : b ≠ b₀ := fun e => ha (hR a a₀ b (e.symm ▸ hab) (e.symm ▸ h₀))
      have ha' : f a ≠ f a₀ := fun e => ha (hf e)
      have hb' : g' b ≠ g' b₀ := fun e => hb (hg' e)
      generalize f a = i at *
      generalize f a₀ = j at *
      generalize g' b = l at *
      generalize g' b₀ = m at *
      cases i <;> cases j <;> cases l <;> cases m <;> simp_all
  · exact ⟨f, g, hf, hg, fun a b hab => (h ⟨a, b, hab⟩).elim⟩

theorem letter_signs_of_isString {Q : BoundQuiver} (hQ : Q.IsString) :
    ∃ s : Letter Q → Bool,
      (∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b) ∧
      (∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b) := by
  classical
  let I (v : Q.Vertex) := {a : Q.Arrow // Q.target a = v}
  let O (v : Q.Vertex) := {a : Q.Arrow // Q.source a = v}
  have colors (v : Q.Vertex) : ∃ (f : I v → Bool) (g : O v → Bool),
      Function.Injective f ∧ Function.Injective g ∧
        ∀ a b, ¬ Q.zeroPair a.val b.val → f a ≠ g b := by
    letI : Finite (I v) := (hQ.1 v).2.2.2
    letI : Finite (O v) := (hQ.1 v).2.2.1
    have hI : Nat.card (I v) ≤ 2 := by rw [← Set.ncard_ofPred]; exact (hQ.1 v).2.1
    have hO : Nat.card (O v) ≤ 2 := by rw [← Set.ncard_ofPred]; exact (hQ.1 v).1
    exact matched_bool_embeddings hI hO (fun a b => ¬ Q.zeroPair a.val b.val)
      (fun a b c hab hac => Subtype.ext (hQ.2.1 a.val b.val c.val
        (a.property.trans b.property.symm) (a.property.trans c.property.symm) hab hac))
      (fun a b c hac hbc => Subtype.ext (hQ.2.2 c.val a.val b.val
        (a.property.trans c.property.symm) (b.property.trans c.property.symm) hac hbc))
  choose f g hf hg hfg using colors
  let s : Letter Q → Bool := fun a =>
    if a.forward then g (Q.source a.arrow) ⟨a.arrow, rfl⟩
    else f (Q.target a.arrow) ⟨a.arrow, rfl⟩
  have fi (a : Q.Arrow) (v : Q.Vertex) (e : Q.target a = v) :
      f (Q.target a) ⟨a, rfl⟩ = f v ⟨a, e⟩ := by cases e; rfl
  have go (a : Q.Arrow) (v : Q.Vertex) (e : Q.source a = v) :
      g (Q.source a) ⟨a, rfl⟩ = g v ⟨a, e⟩ := by cases e; rfl
  refine ⟨s, ?_, ?_⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ h₁ h₂ h₃
    change i = j at h₂
    subst j
    cases i
    · change Q.target a = Q.target b at h₁
      have h : f (Q.target b) ⟨a, h₁⟩ = f (Q.target b) ⟨b, rfl⟩ := (fi a _ h₁).symm.trans h₃
      have e := congrArg Subtype.val (hf _ h)
      cases e
      rfl
    · change Q.source a = Q.source b at h₁
      have h : g (Q.source b) ⟨a, h₁⟩ = g (Q.source b) ⟨b, rfl⟩ := (go a _ h₁).symm.trans h₃
      have e := congrArg Subtype.val (hg _ h)
      cases e
      rfl
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    cases i <;> cases j
    · have e : Q.source a = Q.target b := h.1
      have h0 := hfg (Q.target b) ⟨b, rfl⟩ ⟨a, e⟩ (h.2.2.2 rfl rfl)
      exact fun he => h0 (he.symm.trans (go a _ e))
    · intro h0
      have e : Q.source a = Q.source b := h.1
      have h1 : g (Q.source b) ⟨a, e⟩ = g (Q.source b) ⟨b, rfl⟩ :=
        (go a _ e).symm.trans h0
      have h2 := congrArg Subtype.val (hg _ h1)
      exact h.2.1 (by cases h2; rfl)
    · intro h0
      have e : Q.target a = Q.target b := h.1
      have h1 : f (Q.target b) ⟨a, e⟩ = f (Q.target b) ⟨b, rfl⟩ :=
        (fi a _ e).symm.trans h0
      have h2 := congrArg Subtype.val (hf _ h1)
      exact h.2.1 (by cases h2; rfl)
    · have e : Q.target a = Q.source b := h.1
      have h0 := hfg (Q.source b) ⟨a, e⟩ ⟨b, rfl⟩ (h.2.2.1 rfl rfl)
      exact fun he => h0 ((fi a _ e).symm.trans he)

private theorem same_sign_branch_gap {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
    (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
    (v : Q.Vertex) (a b : Q.Arrow) (ha : Q.target a = v) (hb : Q.source b = v)
    (h : s ⟨a, false⟩ = s ⟨b, true⟩) :
    let A : M.obj (Q.source a) →ₗ[k] M.obj v :=
      (M.map a ≫ eqToHom (congrArg M.obj ha)).hom
    let B : M.obj v →ₗ[k] M.obj (Q.target b) :=
      (eqToHom (congrArg M.obj hb.symm) ≫ M.map b).hom
    A.range ≤ B.ker := by
  let e : Q.target a = Q.source b := ha.trans hb.symm
  have hz : Q.zeroPair a b := by
    by_contra hne
    apply hs ⟨a, true⟩ ⟨b, true⟩ _ h
    refine ⟨e, ?_, fun _ _ => hne, ?_⟩
    · intro eq
      have h' := congrArg Letter.forward eq
      cases h'
    · intro eq
      cases eq
  intro A B x hx
  obtain ⟨y, rfl⟩ := hx
  have hzero := M.zero_comp a b e hz
  have hcat : (M.map a ≫ eqToHom (congrArg M.obj ha)) ≫
      (eqToHom (congrArg M.obj hb.symm) ≫ M.map b) = 0 := by
    rw [Category.assoc, ← Category.assoc (eqToHom (congrArg M.obj ha)), eqToHom_trans]
    exact hzero
  exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcat) y)

end P2505_13412.BoundQuiver

open CategoryTheory

noncomputable section

namespace P2505_13412.BoundQuiver

abbrev SignedVertex (Q : BoundQuiver) := Q.Vertex × Bool

private abbrev Rep.branchSystem {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k) :
    BranchSystem k (SignedVertex Q) where
  V p := M.obj p.1
  group _ := inferInstance
  module _ := inferInstance

abbrev Incoming {Q : BoundQuiver} (s : Letter Q → Bool) (p : SignedVertex Q) :=
  {a : Q.Arrow // Q.target a = p.1 ∧ s ⟨a, false⟩ = p.2}

abbrev Outgoing {Q : BoundQuiver} (s : Letter Q → Bool) (p : SignedVertex Q) :=
  {a : Q.Arrow // Q.source a = p.1 ∧ s ⟨a, true⟩ = p.2}

noncomputable def pickOption (A : Type) : Option A :=
  if h : Nonempty A then some (Classical.choice h) else none

theorem pickOption_some {A : Type} [Subsingleton A] (a : A) : pickOption A = some a := by
  classical
  rw [pickOption, dif_pos ⟨a⟩, Subsingleton.elim (Classical.choice ⟨a⟩) a]

theorem incoming_subsingleton {Q : BoundQuiver} {s : Letter Q → Bool}
    (hs : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)
    (p : SignedVertex Q) : Subsingleton (Incoming s p) :=
  ⟨fun a b => Subtype.ext (congrArg Letter.arrow (hs ⟨a.1, false⟩ ⟨b.1, false⟩
    (a.2.1.trans b.2.1.symm) rfl (a.2.2.trans b.2.2.symm)))⟩

theorem outgoing_subsingleton {Q : BoundQuiver} {s : Letter Q → Bool}
    (hs : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)
    (p : SignedVertex Q) : Subsingleton (Outgoing s p) :=
  ⟨fun a b => Subtype.ext (congrArg Letter.arrow (hs ⟨a.1, true⟩ ⟨b.1, true⟩
    (a.2.1.trans b.2.1.symm) rfl (a.2.2.trans b.2.2.symm)))⟩

abbrev nextIncoming {Q : BoundQuiver} {s : Letter Q → Bool} {p : SignedVertex Q} :
    Option (Incoming s p) → SignedVertex Q
  | none => p
  | some a => (Q.source a.1, !s ⟨a.1, true⟩)

abbrev nextOutgoing {Q : BoundQuiver} {s : Letter Q → Bool} {p : SignedVertex Q} :
    Option (Outgoing s p) → SignedVertex Q
  | none => p
  | some a => (Q.target a.1, !s ⟨a.1, false⟩)

def pullIncoming {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
    {s : Letter Q → Bool} {p : SignedVertex Q} (o : Option (Incoming s p)) :
    Submodule k (M.obj (nextIncoming o).1) →o Submodule k (M.obj p.1) :=
  match o with
  | none => ⟨fun _ => ⊥, monotone_const⟩
  | some a =>
    let f := (M.map a.1 ≫ eqToHom (congrArg M.obj a.2.1)).hom
    ⟨Submodule.map f, fun _ _ h => Submodule.map_mono h⟩

def pullOutgoing {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
    {s : Letter Q → Bool} {p : SignedVertex Q} (o : Option (Outgoing s p)) :
    Submodule k (M.obj (nextOutgoing o).1) →o Submodule k (M.obj p.1) :=
  match o with
  | none => ⟨fun _ => ⊤, monotone_const⟩
  | some a =>
    let f := (eqToHom (congrArg M.obj a.2.1.symm) ≫ M.map a.1).hom
    ⟨Submodule.comap f, fun _ _ h => Submodule.comap_mono h⟩

def Rep.signedBranches {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
    (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b) :
    Branches M.branchSystem where
  next p b := match b with
    | false => nextIncoming (pickOption (Incoming s p))
    | true => nextOutgoing (pickOption (Outgoing s p))
  pull p b := match b with
    | false => pullIncoming M (pickOption (Incoming s p))
    | true => pullOutgoing M (pickOption (Outgoing s p))
  low_bot p := by
    change pullIncoming M (pickOption (Incoming s p)) ⊥ = ⊥
    cases pickOption (Incoming s p) with
    | none => rfl
    | some a => exact Submodule.map_bot _
  high_top p := by
    change pullOutgoing M (pickOption (Outgoing s p)) ⊤ = ⊤
    cases pickOption (Outgoing s p) with
    | none => rfl
    | some a => exact Submodule.comap_top _
  mid p := by
    change pullIncoming M (pickOption (Incoming s p)) ⊤ ≤ pullOutgoing M (pickOption (Outgoing s p)) ⊥
    cases pickOption (Incoming s p) with
    | none => exact bot_le
    | some a =>
      cases pickOption (Outgoing s p) with
      | none => exact le_top
      | some b =>
        change Submodule.map (M.map a.1 ≫ eqToHom (congrArg M.obj a.2.1)).hom ⊤ ≤
          Submodule.comap (eqToHom (congrArg M.obj b.2.1.symm) ≫ M.map b.1).hom ⊥
        rw [Submodule.map_top, Submodule.comap_bot]
        exact same_sign_branch_gap M s hs p.1 a.1 b.1 a.2.1 b.2.1 (a.2.2.trans b.2.2.symm)

private theorem Rep.signedBranches_next_letter {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
    (s : Letter Q → Bool)
    (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
    (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)
    (a : Letter Q) : (M.signedBranches s hs).next (a.start, s a) a.forward =
      (a.finish, !s a.reverse) := by
  obtain ⟨a, b⟩ := a
  cases b
  · change nextIncoming (pickOption (Incoming s (Q.target a, s ⟨a, false⟩))) = _
    rw [@pickOption_some _ (incoming_subsingleton hu (Q.target a, s ⟨a, false⟩)) ⟨a, rfl, rfl⟩]
    rfl
  · change nextOutgoing (pickOption (Outgoing s (Q.source a, s ⟨a, true⟩))) = _
    rw [@pickOption_some _ (outgoing_subsingleton hu (Q.source a, s ⟨a, true⟩)) ⟨a, rfl, rfl⟩]
    rfl

private theorem Rep.signedBranches_next_follows {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
    (s : Letter Q → Bool)
    (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
    (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)
    (a b : Letter Q) (hab : a.Follows b) :
    (M.signedBranches s hs).next (a.start, s a) a.forward = (b.start, s b) := by
  rw [M.signedBranches_next_letter s hs hu, hab.1]
  have h := hs a b hab
  cases hsa : s a.reverse <;> cases hsb : s b <;> simp_all

theorem Rep.signedTree_absent_incoming {Q : BoundQuiver} {k : Type} [Field k]
    (M : Q.Rep k) (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
    (p : SignedVertex Q) (w : List Bool)
    (h : pickOption (Incoming s ((M.signedBranches s hs).walk p w).state) = none) :
    let T := (M.signedBranches s hs).toCutTree p
    T.hi (w ++ [false]) = T.lo (w ++ [false]) := by
  let B := M.signedBranches s hs
  let C := B.walk p w
  change (B.walk p (w ++ [false])).pull ⊤ = (B.walk p (w ++ [false])).pull ⊥
  rw [B.walk_append]
  change C.pull (pullIncoming M (pickOption (Incoming s C.state)) ⊤) =
    C.pull (pullIncoming M (pickOption (Incoming s C.state)) ⊥)
  rw [show pickOption (Incoming s C.state) = none from h]
  rfl

theorem Rep.signedTree_absent_outgoing {Q : BoundQuiver} {k : Type} [Field k]
    (M : Q.Rep k) (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
    (p : SignedVertex Q) (w : List Bool)
    (h : pickOption (Outgoing s ((M.signedBranches s hs).walk p w).state) = none) :
    let T := (M.signedBranches s hs).toCutTree p
    T.hi (w ++ [true]) = T.lo (w ++ [true]) := by
  let B := M.signedBranches s hs
  let C := B.walk p w
  change (B.walk p (w ++ [true])).pull ⊤ = (B.walk p (w ++ [true])).pull ⊥
  rw [B.walk_append]
  change C.pull (pullOutgoing M (pickOption (Outgoing s C.state)) ⊤) =
    C.pull (pullOutgoing M (pickOption (Outgoing s C.state)) ⊥)
  rw [show pickOption (Outgoing s C.state) = none from h]
  rfl

private theorem Rep.signedTree_covers {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
    (hM : M.PFD) (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
    (p : SignedVertex Q) (A : Set (M.obj p.1)) (hA : A.Nonempty) (hn : 0 ∉ A) :
    let T := (M.signedBranches s hs).toCutTree p
    (∃ w : List Bool, (A ∩ (T.lo (w ++ [true]) : Set _)).Nonempty ∧
      Disjoint A (T.hi (w ++ [false]) : Set _)) ∨
    (∃ b : ℕ → Bool, (A ∩ (((⨅ n, T.hi (T.route b n)) : Submodule k _) : Set _)).Nonempty ∧
      Disjoint A (((⨆ n, T.lo (T.route b n)) : Submodule k _) : Set _)) := by
  letI : Module.Finite k (M.obj p.1) := hM p.1
  exact ((M.signedBranches s hs).toCutTree p).covers A hA hn

end P2505_13412.BoundQuiver
