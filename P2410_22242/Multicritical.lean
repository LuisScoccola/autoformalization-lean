import P2410_22242.Graphs
import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# 2410.22242, Section 4.3: multi-critical filtrations

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, page 16.

The paper leaves the correctness of the construction to the reader and suggests a bijection of
the persistent sets `π₀`. The statements below are about these bijections at each grade.
-/

open CategoryTheory

noncomputable section

namespace P2410_22242

/-- Section 4.3 (p. 16). A finite multi-critical filtration of a graph by a lattice `P`:
`f_V : V → Parts_f(P)`, `f_E : E → Parts_f(P)`, such that for every `e` and `p ∈ f_E(e)` there are
`q₀ ∈ f_V(e₀)` and `q₁ ∈ f_V(e₁)` with `q₀, q₁ ≤ p`. -/
structure MGraph (P : Type) [Lattice P] where
  V : Type
  E : Type
  [instFintypeV : Fintype V]
  [instFintypeE : Fintype E]
  [instDecEqV : DecidableEq V]
  [instDecEqE : DecidableEq E]
  src : E → V
  tgt : E → V
  fv : V → Finset P
  fe : E → Finset P
  fv_ne : ∀ v, (fv v).Nonempty
  fe_ne : ∀ e, (fe e).Nonempty
  crit : ∀ e, ∀ p ∈ fe e, (∃ q ∈ fv (src e), q ≤ p) ∧ (∃ q ∈ fv (tgt e), q ≤ p)

attribute [instance] MGraph.instFintypeV MGraph.instFintypeE MGraph.instDecEqV
  MGraph.instDecEqE

namespace MGraph

variable {P : Type} [Lattice P] (G : MGraph P)

/-- Section 4.3 (p. 16). Two vertices of the sublevel graph at `r` joined by an edge born at some
grade `≤ r`. -/
def AdjAt (r : P) (x y : {v : G.V // ∃ p ∈ G.fv v, p ≤ r}) : Prop :=
  ∃ e, (∃ p ∈ G.fe e, p ≤ r) ∧ G.src e = x.1 ∧ G.tgt e = y.1

/-- Section 4.3 (p. 16). `π₀((G, f)_r)` for a multi-critical filtration. -/
def pi0 (r : P) : Type := Quot (G.AdjAt r)

open scoped Classical in
/-- Section 4.3 (p. 16). The set `E_v''` of pairs `(p, p')` with `p ≠ p' ∈ f_V(v)`. -/
def pairs (v : G.V) : Finset (P × P) := (G.fv v ×ˢ G.fv v).filter fun x => x.1 ≠ x.2

/-- Section 4.3 (p. 16). `φ(v, p, p') = p ∨ p'`. -/
def pairJoin (x : P × P) : P := x.1 ⊔ x.2

open scoped Classical in
/-- Section 4.3 (p. 16). `q` is a minimal element of `φ(E_v'')`. -/
def MinJoin (v : G.V) (q : P) : Prop :=
  q ∈ (G.pairs v).image pairJoin ∧ ∀ q' ∈ (G.pairs v).image pairJoin, q' ≤ q → q' = q

open scoped Classical in
/-- Section 4.3 (p. 16). `φ(S)` contains all the minimal elements of `φ(E_v'')`. -/
def CoversMinJoins (v : G.V) (S : Finset (P × P)) : Prop :=
  ∀ q, G.MinJoin v q → q ∈ S.image pairJoin

/-- Section 4.3 (p. 16). `V' = {(v, p) : v ∈ V, p ∈ f_V(v)}`. -/
abbrev V' : Type := Σ v : G.V, {p // p ∈ G.fv v}

/-- Section 4.3 (p. 16). `f_{V'}(v, p) = p`. -/
def fv' (w : G.V') : P := w.2.1

/-- Section 4.3 (p. 16). The choices of the construction: the sets `E_v' ⊆ E_v''`, and for each
edge copy `(e, p)` the grades `q₀ ∈ f_V(e₀)` and `q₁ ∈ f_V(e₁)` with `q₀, q₁ ≤ p`. -/
structure Choice where
  Ev : G.V → Finset (P × P)
  Ev_sub : ∀ v, Ev v ⊆ G.pairs v
  q0 : G.E → P → P
  q1 : G.E → P → P
  q0_mem : ∀ e p, p ∈ G.fe e → q0 e p ∈ G.fv (G.src e) ∧ q0 e p ≤ p
  q1_mem : ∀ e p, p ∈ G.fe e → q1 e p ∈ G.fv (G.tgt e) ∧ q1 e p ≤ p

namespace Choice

variable {G} (C : G.Choice)

/-- Section 4.3 (p. 16). The choice of the paper: `E_v'` has minimal cardinality among the
subsets `S ⊆ E_v''` such that `φ(S)` contains all the minimal elements of `φ(E_v'')`. -/
def PaperChoice : Prop :=
  ∀ v, G.CoversMinJoins v (C.Ev v) ∧
    ∀ S ⊆ G.pairs v, G.CoversMinJoins v S → (C.Ev v).card ≤ S.card

/-- Obligation of `src'` and `tgt'`: the grades of a pair of `E_v'` are in `f_V(v)`. -/
theorem mem_fv_of_mem_Ev {v : G.V} {x : P × P} (hx : x ∈ C.Ev v) :
    x.1 ∈ G.fv v ∧ x.2 ∈ G.fv v := by
  have h := C.Ev_sub v hx
  simp only [pairs, Finset.mem_filter, Finset.mem_product] at h
  exact h.1

/-- Section 4.3 (p. 16). `E' = ⋃_v E_v' ∪ E'_edg`. -/
abbrev E' : Type := (Σ v : G.V, {x // x ∈ C.Ev v}) ⊕ (Σ e : G.E, {p // p ∈ G.fe e})

/-- Section 4.3 (p. 16). `∂'(v, p, p') = ((v, p), (v, p'))` and `∂'(e, p) = ((e₀, q₀), (e₁, q₁))`,
first component. -/
def src' : C.E' → G.V' :=
  Sum.elim (fun x => ⟨x.1, x.2.1.1, (C.mem_fv_of_mem_Ev x.2.2).1⟩)
    (fun y => ⟨G.src y.1, C.q0 y.1 y.2.1, (C.q0_mem y.1 y.2.1 y.2.2).1⟩)

/-- Section 4.3 (p. 16). `∂'`, second component. -/
def tgt' : C.E' → G.V' :=
  Sum.elim (fun x => ⟨x.1, x.2.1.2, (C.mem_fv_of_mem_Ev x.2.2).2⟩)
    (fun y => ⟨G.tgt y.1, C.q1 y.1 y.2.1, (C.q1_mem y.1 y.2.1 y.2.2).1⟩)

/-- Section 4.3 (p. 16). `f_{E'}(v, p, p') = p ∨ p'` and `f_{E'}(e, p) = p`. -/
def fe' : C.E' → P := Sum.elim (fun x => pairJoin x.2.1) (fun y => y.2.1)

/-- Obligation of `toFGraph`. -/
theorem le_src' (e : C.E') : G.fv' (C.src' e) ≤ C.fe' e := by
  rcases e with x | y
  · exact le_sup_left
  · exact (C.q0_mem y.1 y.2.1 y.2.2).2

/-- Obligation of `toFGraph`. -/
theorem le_tgt' (e : C.E') : G.fv' (C.tgt' e) ≤ C.fe' e := by
  rcases e with x | y
  · exact le_sup_right
  · exact (C.q1_mem y.1 y.2.1 y.2.2).2

open scoped Classical in
/-- Section 4.3 (p. 16). The 1-critical filtered graph `(V', E', ∂', f_{V'}, f_{E'})`. -/
def toFGraph : FGraph P where
  V := G.V'
  E := C.E'
  src := C.src'
  tgt := C.tgt'
  fv := G.fv'
  fe := C.fe'
  le_src := C.le_src'
  le_tgt := C.le_tgt'

/-- Section 4.3 (p. 16). The vertex map `(v, p) ↦ v` on sublevel sets. -/
def projVert (r : P) (x : {w : C.toFGraph.V // C.toFGraph.fv w ≤ r}) :
    {v : G.V // ∃ p ∈ G.fv v, p ≤ r} :=
  ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩

/-- Obligation of `projPi0`: `(v, p) ↦ v` maps adjacent vertices to adjacent or equal vertices.
-/
theorem projVert_adj (r : P) (x y : {w : C.toFGraph.V // C.toFGraph.fv w ≤ r})
    (h : C.toFGraph.AdjAt r x y) :
    Relation.EqvGen (G.AdjAt r) (C.projVert r x) (C.projVert r y) := by
  obtain ⟨e, he, h1, h2⟩ := h
  rcases e with z | y'
  · have a : z.1 = x.1.1 := congrArg (fun a : G.V' => a.1) h1
    have b : z.1 = y.1.1 := congrArg (fun a : G.V' => a.1) h2
    have : C.projVert r x = C.projVert r y := Subtype.ext (a.symm.trans b)
    rw [this]
    exact Relation.EqvGen.refl _
  · have a : G.src y'.1 = x.1.1 := congrArg (fun a : G.V' => a.1) h1
    have b : G.tgt y'.1 = y.1.1 := congrArg (fun a : G.V' => a.1) h2
    exact Relation.EqvGen.rel _ _ ⟨y'.1, ⟨y'.2.1, y'.2.2, he⟩, a, b⟩

/-- Section 4.3 (p. 16). The map `π₀(V', E', ∂', f_{V'}, f_{E'})_r → π₀(G, f)_r` induced by
`|(v, p)| ↦ |v|`, `|(v, p, p')| ↦ |v|`, `|(e, p)| ↦ |e|`. -/
def projPi0 (r : P) : C.toFGraph.pi0 r → G.pi0 r :=
  Quot.lift (fun x => Quot.mk _ (C.projVert r x))
    (fun x y h => Quot.eqvGen_sound (C.projVert_adj r x y h))

end Choice

/-- The vertex grades of `mc1`. -/
def mc1Fv (_ : Unit) : Finset ℝ := {0, 1, 2}

/-- Obligation of `mc1`. -/
theorem mc1_fv_ne (v : Unit) : (mc1Fv v).Nonempty := by
  exact ⟨0, by simp [mc1Fv]⟩

/-- One vertex born at `0`, `1`, and `2`, and no edges, filtered by `ℝ`. -/
def mc1 : MGraph ℝ where
  V := Unit
  E := Empty
  src := Empty.elim
  tgt := Empty.elim
  fv := mc1Fv
  fe := Empty.elim
  fv_ne := mc1_fv_ne
  fe_ne e := e.elim
  crit e := e.elim

theorem mc1_mem (x : ℝ) : x ∈ mc1.fv () ↔ x = 0 ∨ x = 1 ∨ x = 2 := by
  simp [mc1, mc1Fv]

theorem mc1_minJoin_one : mc1.MinJoin () 1 := by
  classical
  constructor
  · rw [Finset.mem_image]
    refine ⟨(0, 1), ?_, by simp [pairJoin]⟩
    simp [pairs, mc1_mem]
  · intro q' hq' hle
    rw [Finset.mem_image] at hq'
    obtain ⟨⟨a, b⟩, hz, rfl⟩ := hq'
    simp only [pairs, Finset.mem_filter, Finset.mem_product, mc1_mem] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    unfold pairJoin at hle ⊢
    rcases h1 with h | h | h <;> rcases h2 with h' | h' | h' <;> subst h <;> subst h' <;>
      simp at h3 hle ⊢

theorem mc1_minJoin_eq (q : ℝ) (hq : mc1.MinJoin () q) : q = 1 := by
  classical
  obtain ⟨hq1, hq2⟩ := hq
  have h1 : (1 : ℝ) ∈ (mc1.pairs ()).image pairJoin := mc1_minJoin_one.1
  rw [Finset.mem_image] at hq1
  obtain ⟨⟨a, b⟩, hz, rfl⟩ := hq1
  simp only [pairs, Finset.mem_filter, Finset.mem_product, mc1_mem] at hz
  obtain ⟨⟨h1', h2'⟩, h3⟩ := hz
  unfold pairJoin at hq2 ⊢
  rcases h1' with h | h | h <;> rcases h2' with h' | h' | h' <;> subst h <;> subst h' <;>
    simp at h3 ⊢
  all_goals (exfalso; have := hq2 1 h1 (by norm_num); norm_num at this)

theorem mc1_cover (S : Finset (ℝ × ℝ)) (hS : mc1.CoversMinJoins () S) :
    ∃ z ∈ S, z.1 ⊔ z.2 = 1 := by
  classical
  have := hS 1 mc1_minJoin_one
  rw [Finset.mem_image] at this
  exact this

/-- **Gap (error).** Section 4.3 (p. 16): "the 0-dimensional persistent homology of the
1-critical filtered graph `(V', E', ∂', f_{V'}, f_{E'})` is isomorphic to that of `(G, f)`". It is
false. In `mc1`, the joins are `0 ∨ 1 = 1` and `0 ∨ 2 = 1 ∨ 2 = 2`, so the only minimal join is
`1`, and every choice of the paper has one edge at grade `1`. At grade `2`, the copy `(v, 2)` is
not connected to the others: `π₀` has two elements instead of one. A choice of the paper exists,
so the statement is not vacuous. `multicritical_allPairs` is a corrected form. -/
theorem multicritical_counterexample :
    (∃ C : mc1.Choice, C.PaperChoice) ∧
      ∀ C : mc1.Choice, C.PaperChoice → ¬ Function.Bijective (C.projPi0 2) := by
  classical
  have hsub : ({((0 : ℝ), (1 : ℝ))} : Finset (ℝ × ℝ)) ⊆ mc1.pairs () := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [pairs, mc1_mem]
  have hcov1 : mc1.CoversMinJoins () {((0 : ℝ), (1 : ℝ))} := by
    intro q hq
    rw [mc1_minJoin_eq q hq]
    simp [pairJoin]
  refine ⟨?_, ?_⟩
  · refine ⟨{ Ev := fun _ => {((0 : ℝ), (1 : ℝ))}
              Ev_sub := fun _ => hsub
              q0 := fun e _ => Empty.elim e
              q1 := fun e _ => Empty.elim e
              q0_mem := fun e => Empty.elim e
              q1_mem := fun e => Empty.elim e }, ?_⟩
    intro v
    refine ⟨hcov1, fun S _ hS => ?_⟩
    obtain ⟨z, hz, _⟩ := mc1_cover S hS
    simpa using Finset.card_pos.mpr ⟨z, hz⟩
  · intro C hC hbij
    obtain ⟨z0, hz0, hj⟩ := mc1_cover _ (hC ()).1
    have hcard := (hC ()).2 _ hsub hcov1
    rw [Finset.card_singleton] at hcard
    have hone := Finset.card_le_one.mp hcard
    have hall : ∀ z ∈ C.Ev (), z.1 ⊔ z.2 = 1 := fun z hz => by
      rw [hone z hz z0 hz0]; exact hj
    have hadj : ∀ x y : {w : C.toFGraph.V // C.toFGraph.fv w ≤ 2},
        C.toFGraph.AdjAt 2 x y → x.1.2.1 ≠ 2 ∧ y.1.2.1 ≠ 2 := by
      intro x y h
      obtain ⟨e, _, h1, h2⟩ := h
      rcases e with z | y'
      · have a : z.2.1.1 = x.1.2.1 := congrArg (fun a : mc1.V' => a.2.1) h1
        have b : z.2.1.2 = y.1.2.1 := congrArg (fun a : mc1.V' => a.2.1) h2
        have hz := hall z.2.1 z.2.2
        have l1 : z.2.1.1 ≤ 1 := le_sup_left.trans hz.le
        have l2 : z.2.1.2 ≤ 1 := le_sup_right.trans hz.le
        rw [← a, ← b]
        constructor <;> intro h <;> linarith
      · exact y'.1.elim
    let f : C.toFGraph.pi0 2 → Prop :=
      Quot.lift (fun w => w.1.2.1 = 2) (fun x y h => by
        have := hadj x y h
        exact propext (iff_of_false this.1 this.2))
    have h2 : (2 : ℝ) ∈ mc1.fv () := (mc1_mem 2).2 (Or.inr (Or.inr rfl))
    have h0 : (0 : ℝ) ∈ mc1.fv () := (mc1_mem 0).2 (Or.inl rfl)
    have hab : (Quot.mk _ ⟨⟨(), ⟨2, h2⟩⟩, le_rfl⟩ : C.toFGraph.pi0 2) =
        Quot.mk _ ⟨⟨(), ⟨0, h0⟩⟩, (by show (0:ℝ) ≤ 2; norm_num)⟩ :=
      hbij.1 rfl
    have := congrArg f hab
    simp [f] at this

theorem sameVertex (C : G.Choice) (hC : ∀ v, C.Ev v = G.pairs v) (r : P) (v : G.V) (p p' : P)
    (hp : p ∈ G.fv v) (hp' : p' ∈ G.fv v) (h1 : p ≤ r) (h2 : p' ≤ r) :
    (Quot.mk (C.toFGraph.AdjAt r) ⟨⟨v, ⟨p, hp⟩⟩, h1⟩ : C.toFGraph.pi0 r) =
      Quot.mk _ ⟨⟨v, ⟨p', hp'⟩⟩, h2⟩ := by
  by_cases h : p = p'
  · subst h; rfl
  · apply Quot.sound
    refine ⟨Sum.inl ⟨v, ⟨(p, p'), ?_⟩⟩, ?_, rfl, rfl⟩
    · rw [hC]; simp [pairs, hp, hp', h]
    · exact sup_le h1 h2

/-- Section 4.3 (p. 16). The map of connected components is a bijection at every grade `r`, for every choice of `q₀` and `q₁`.

**Gap (error).** The covering and minimum-cardinality conditions on `E_v'` need not preserve connected components.

**Change.** Uses all pairs, `E_v' = E_v''`, instead of choosing a minimum-cardinality subset that covers the minimal joins. -/
theorem multicritical_allPairs (C : G.Choice) (hC : ∀ v, C.Ev v = G.pairs v) (r : P) :
    Function.Bijective (C.projPi0 r) := by
  constructor
  · classical
    let s : {v : G.V // ∃ p ∈ G.fv v, p ≤ r} → C.toFGraph.pi0 r := fun v =>
      Quot.mk _ ⟨⟨v.1, ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩⟩,
        (Classical.choose_spec v.2).2⟩
    have hs : ∀ x y, G.AdjAt r x y → s x = s y := by
      intro x y h
      obtain ⟨e, ⟨p, hp, hpr⟩, hsrc, htgt⟩ := h
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      simp only at hsrc htgt
      subst hsrc htgt
      have l0 := C.q0_mem e p hp
      have l1 := C.q1_mem e p hp
      have e1 : s ⟨G.src e, hx⟩ =
          (Quot.mk (C.toFGraph.AdjAt r) ⟨⟨G.src e, ⟨C.q0 e p, l0.1⟩⟩, l0.2.trans hpr⟩ :
            C.toFGraph.pi0 r) :=
        sameVertex G C hC r _ _ _ _ _ _ _
      have e2 : (Quot.mk (C.toFGraph.AdjAt r) ⟨⟨G.src e, ⟨C.q0 e p, l0.1⟩⟩, l0.2.trans hpr⟩ :
            C.toFGraph.pi0 r) =
          Quot.mk _ ⟨⟨G.tgt e, ⟨C.q1 e p, l1.1⟩⟩, l1.2.trans hpr⟩ :=
        Quot.sound ⟨Sum.inr ⟨e, ⟨p, hp⟩⟩, hpr, rfl, rfl⟩
      have e3 : s ⟨G.tgt e, hy⟩ =
          (Quot.mk (C.toFGraph.AdjAt r) ⟨⟨G.tgt e, ⟨C.q1 e p, l1.1⟩⟩, l1.2.trans hpr⟩ :
            C.toFGraph.pi0 r) :=
        sameVertex G C hC r _ _ _ _ _ _ _
      exact e1.trans (e2.trans e3.symm)
    have hleft : Function.LeftInverse (Quot.lift s hs) (C.projPi0 r) := by
      intro a
      induction a using Quot.ind with
      | _ w =>
        obtain ⟨⟨v, p, hp⟩, hw⟩ := w
        exact sameVertex G C hC r _ _ _ _ _ _ _
    exact hleft.injective
  · intro a
    induction a using Quot.ind with
    | _ w =>
      obtain ⟨v, hv⟩ := w
      obtain ⟨p, hp, hpr⟩ := hv
      exact ⟨Quot.mk _ ⟨⟨v, ⟨p, hp⟩⟩, hpr⟩, rfl⟩

def pi0Functor : P ⥤ Type where
  obj := G.pi0
  map h := ↾(Quot.map (fun x => ⟨x.1, by
    obtain ⟨p, hp, hx⟩ := x.2
    exact ⟨p, hp, hx.trans (leOfHom h)⟩⟩) (by
      rintro x y ⟨e, ⟨p, hp, hb⟩, hs, ht⟩
      exact ⟨e, ⟨p, hp, hb.trans (leOfHom h)⟩, hs, ht⟩))
  map_id _ := by
    ext x
    induction x using Quot.ind
    rfl
  map_comp _ _ := by
    ext x
    induction x using Quot.ind
    rfl

def _root_.P2410_22242.FGraph.pi0Functor (F : FGraph P) : P ⥤ Type where
  obj := F.pi0
  map h := ↾(Quot.map (fun x => ⟨x.1, x.2.trans (leOfHom h)⟩) (by
    rintro x y ⟨e, he, hs, ht⟩
    exact ⟨e, he.trans (leOfHom h), hs, ht⟩))
  map_id _ := by
    ext x
    induction x using Quot.ind
    rfl
  map_comp _ _ := by
    ext x
    induction x using Quot.ind
    rfl

def multicritical_allPairs_pi0 (C : G.Choice) (hC : ∀ v, C.Ev v = G.pairs v) :
    C.toFGraph.pi0Functor ≅ G.pi0Functor :=
  NatIso.ofComponents (fun r => (Equiv.ofBijective (C.projPi0 r)
    (multicritical_allPairs G C hC r)).toIso) (by
      intro r s h
      ext x
      induction x using Quot.ind
      rfl)

def _root_.P2410_22242.FGraph.pi0ToH0 (F : FGraph P) (k : Type) [Field k] :
    F.pi0Functor ⋙ ModuleCat.free k ≅ F.H0 k := by
  let e (r : P) := (F.lemma2_1 k r).choose
  refine NatIso.ofComponents (fun r => (e r).toModuleIso) ?_
  intro r s h
  apply ModuleCat.free_hom_ext
  intro x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨v, hv⟩ := x
    change ((e s) ((ModuleCat.free k).map (F.pi0Functor.map h)
      (ModuleCat.freeMk (F.comp r v hv)))) =
      (F.H0 k).map h ((e r) (ModuleCat.freeMk (F.comp r v hv)))
    have hfree := ModuleCat.free_map_apply (R := k) (F.pi0Functor.map h)
      (show F.pi0Functor.obj r from F.comp r v hv)
    rw [hfree]
    change (e s) (Finsupp.single (F.comp s v (hv.trans (leOfHom h))) 1) =
      (F.H0 k).map h ((e r) (Finsupp.single (F.comp r v hv) 1))
    rw [(F.lemma2_1 k s).choose_spec, (F.lemma2_1 k r).choose_spec]
    have hn := congrArg (fun t => t.hom (((F.C0 k).map (homOfLE hv)).hom (gen F.V F.fv v)))
      ((Limits.cokernel.π (F.del1 k)).naturality h)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
    have hm : (F.C0 k).map (homOfLE (hv.trans (leOfHom h))) =
        (F.C0 k).map (homOfLE hv) ≫ (F.C0 k).map h :=
      (F.C0 k).map_comp (homOfLE hv) h
    unfold FGraph.vertexClass
    rw [hm, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact hn

def multicritical_allPairs_H0 (C : G.Choice) (hC : ∀ v, C.Ev v = G.pairs v)
    (k : Type) [Field k] : C.toFGraph.H0 k ≅ G.pi0Functor ⋙ ModuleCat.free k :=
  (C.toFGraph.pi0ToH0 k).symm ≪≫ Functor.isoWhiskerRight (multicritical_allPairs_pi0 G C hC) _

end MGraph

end P2410_22242
