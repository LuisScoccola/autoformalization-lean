import P2505_13412.StringWordCore

open CategoryTheory CategoryTheory.Limits
open scoped Classical

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k]

structure OccurrenceLifts (O : Occurrences Q k) (M : Q.Rep k) where
  lift : ∀ v, O.Fiber v → O.space →ₗ[k] M.obj v
  hit : ∀ (a : Q.Arrow) (i : O.Fiber (Q.source a)) (j : O.Fiber (Q.target a)),
    O.directed a i.val j.val → ∀ x,
      (M.map a).hom (lift _ i x) = lift _ j (O.coefficient a i.val j.val x)
  miss : ∀ (a : Q.Arrow) (i : O.Fiber (Q.source a)),
    (¬ ∃ j : O.Fiber (Q.target a), O.directed a i.val j.val) → ∀ x,
      (M.map a).hom (lift _ i x) = 0

namespace OccurrenceLifts

variable {O : Occurrences Q k} {M : Q.Rep k}

def atFiber (f : ∀ i : O.Position, O.space →ₗ[k] M.obj (O.vertex i))
    (v : Q.Vertex) (i : O.Fiber v) : O.space →ₗ[k] M.obj v :=
  (eqToHom (congrArg M.obj i.property)).hom.comp (f i.val)

@[simp] theorem atFiber_self (f : ∀ i : O.Position, O.space →ₗ[k] M.obj (O.vertex i))
    (i : O.Position) : atFiber f (O.vertex i) ⟨i, rfl⟩ = f i := by
  change (eqToHom (rfl : M.obj (O.vertex i) = M.obj (O.vertex i))).hom.comp (f i) = f i
  rw [eqToHom_refl]
  rfl

private theorem comm (L : OccurrenceLifts O M) (a : Q.Arrow) :
    O.map a ≫ ModuleCat.ofHom (Finsupp.lsum k (L.lift (Q.target a))) =
      ModuleCat.ofHom (Finsupp.lsum k (L.lift (Q.source a))) ≫ M.map a := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i x
  change Finsupp.lsum k (L.lift (Q.target a))
      (Finsupp.lsum k (fun p : O.Fiber (Q.source a) =>
        if h : ∃ j : O.Fiber (Q.target a), O.directed a p.val j.val then
          (Finsupp.lsingle h.choose).comp (O.coefficient a p.val h.choose.val)
        else 0) (Finsupp.single i x)) =
    (M.map a).hom (Finsupp.lsum k (L.lift (Q.source a)) (Finsupp.single i x))
  simp only [Finsupp.lsum_single]
  split_ifs with h
  · simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single] using
      (L.hit a i h.choose h.choose_spec x).symm
  · simpa only [LinearMap.zero_apply, map_zero] using (L.miss a i h x).symm

def fromPath (W : PathWord Q) (L : OccurrenceLifts (W.occurrences k) M) : Map (W.rep k) M :=
  ⟨fun v => ModuleCat.ofHom (Finsupp.lsum k (L.lift v)), L.comm⟩

def fromCycle (W : CycleWord Q) (A : LaurentSpace k) (L : OccurrenceLifts (W.occurrences A) M) :
    Map (W.rep A) M :=
  ⟨fun v => ModuleCat.ofHom (Finsupp.lsum k (L.lift v)), L.comm⟩

@[simp] theorem fromPath_app_single (W : PathWord Q) (L : OccurrenceLifts (W.occurrences k) M)
    (v : Q.Vertex) (i : (W.occurrences k).Fiber v) (x : k) :
    ((fromPath W L).app v).hom (Finsupp.single i x) = L.lift v i x :=
  Finsupp.lsum_single k (L.lift v) i x

@[simp] theorem fromCycle_app_single (W : CycleWord Q) (A : LaurentSpace k)
    (L : OccurrenceLifts (W.occurrences A) M) (v : Q.Vertex) (i : (W.occurrences A).Fiber v)
    (x : A.space) :
    ((fromCycle W A L).app v).hom (Finsupp.single i x) = L.lift v i x :=
  Finsupp.lsum_single k (L.lift v) i x

def ofPathEdges (W : PathWord Q)
    (f : ∀ v, (W.occurrences k).Fiber v → k →ₗ[k] M.obj v)
    (forward : ∀ (a : Q.Arrow) (i : (W.occurrences k).Fiber (Q.source a))
      (j : (W.occurrences k).Fiber (Q.target a)) (hi : i.val.val + 1 ∈ W.positions),
      W.letter i.val hi = ⟨a, true⟩ → j.val.val = i.val.val + 1 → ∀ x,
        (M.map a).hom (f _ i x) = f _ j x)
    (backward : ∀ (a : Q.Arrow) (i : (W.occurrences k).Fiber (Q.source a))
      (j : (W.occurrences k).Fiber (Q.target a)) (hj : j.val.val + 1 ∈ W.positions),
      W.letter j.val hj = ⟨a, false⟩ → i.val.val = j.val.val + 1 → ∀ x,
        (M.map a).hom (f _ i x) = f _ j x)
    (miss : ∀ (a : Q.Arrow) (i : (W.occurrences k).Fiber (Q.source a)),
      (¬ ∃ j : (W.occurrences k).Fiber (Q.target a), (W.occurrences k).directed a i.val j.val) → ∀ x,
        (M.map a).hom (f _ i x) = 0) : OccurrenceLifts (W.occurrences k) M where
  lift := f
  hit a i j h x := by
    change (M.map a).hom (f _ i x) = f _ j x
    rcases h with ⟨hi, hh, e⟩ | ⟨hj, hh, e⟩
    · exact forward a i j hi hh e x
    · exact backward a i j hj hh e x
  miss := miss

theorem cycleForwardCoefficient (W : CycleWord Q) (A : LaurentSpace k) (a : Q.Arrow)
    (i : Fin W.length) (h : W.letter i = ⟨a, true⟩) :
    (W.occurrences A).coefficient a i (W.next i) =
      if i.val + 1 = W.length then A.monodromy.toLinearMap else LinearMap.id := by
  have hn : W.letter (W.next i) ≠ ⟨a, false⟩ := by
    intro hh
    have hf := W.follows i
    change (W.letter i).Follows (W.letter (W.next i)) at hf
    rw [h, hh] at hf
    exact hf.2.1 rfl
  simp only [CycleWord.occurrences, h, eq_self, true_and, hn, false_and, ite_false]
  split_ifs <;> rfl

theorem cycleBackwardCoefficient (W : CycleWord Q) (A : LaurentSpace k) (a : Q.Arrow)
    (j : Fin W.length) (h : W.letter j = ⟨a, false⟩) :
    (W.occurrences A).coefficient a (W.next j) j =
      if j.val + 1 = W.length then A.monodromy.symm.toLinearMap else LinearMap.id := by
  have hn : W.letter (W.next j) ≠ ⟨a, true⟩ := by
    intro hh
    have hf := W.follows j
    change (W.letter j).Follows (W.letter (W.next j)) at hf
    rw [h, hh] at hf
    exact hf.2.1 rfl
  simp only [CycleWord.occurrences, h, eq_self, true_and, hn, false_and, ite_false]
  split_ifs <;> rfl

private theorem applyMonodromyIte {V : ModuleCat k} (T : V ≃ₗ[k] V)
    (p : Prop) (d₁ d₂ : Decidable p) (x : V) :
    (@ite (V →ₗ[k] V) p d₁ T.toLinearMap LinearMap.id) x = @ite V p d₂ (T x) x := by
  have he : d₂ = d₁ := Subsingleton.elim _ _
  subst d₂
  cases d₁ <;> rfl

def ofCycleEdges (W : CycleWord Q) (A : LaurentSpace k)
    (f : ∀ v, (W.occurrences A).Fiber v → A.space →ₗ[k] M.obj v)
    (forward : ∀ (a : Q.Arrow) (i : (W.occurrences A).Fiber (Q.source a))
      (j : (W.occurrences A).Fiber (Q.target a)),
      W.letter i.val = ⟨a, true⟩ → j.val = W.next i.val → ∀ x,
        (M.map a).hom (f _ i x) = f _ j (if i.val.val + 1 = W.length then A.monodromy x else x))
    (backward : ∀ (a : Q.Arrow) (i : (W.occurrences A).Fiber (Q.source a))
      (j : (W.occurrences A).Fiber (Q.target a)),
      W.letter j.val = ⟨a, false⟩ → i.val = W.next j.val → ∀ x,
        (M.map a).hom (f _ i x) = f _ j (if j.val.val + 1 = W.length then A.monodromy.symm x else x))
    (miss : ∀ (a : Q.Arrow) (i : (W.occurrences A).Fiber (Q.source a)),
      (¬ ∃ j : (W.occurrences A).Fiber (Q.target a), (W.occurrences A).directed a i.val j.val) → ∀ x,
        (M.map a).hom (f _ i x) = 0) : OccurrenceLifts (W.occurrences A) M where
  lift := f
  hit a i j h x := by
    change (M.map a).hom (f _ i x) = f _ j ((W.occurrences A).coefficient a i.val j.val x)
    rcases h with ⟨hh, e⟩ | ⟨hh, e⟩
    · have hc := (congrArg ((W.occurrences A).coefficient a i.val) e).trans
        (cycleForwardCoefficient W A a i.val hh)
      rw [hc]
      exact (forward a i j hh e x).trans (congrArg (f _ j)
        (applyMonodromyIte A.monodromy (i.val.val + 1 = W.length) _ _ x).symm)
    · have hc := (congrArg (fun p => (W.occurrences A).coefficient a p j.val) e).trans
        (cycleBackwardCoefficient W A a j.val hh)
      rw [hc]
      exact (backward a i j hh e x).trans (congrArg (f _ j)
        (applyMonodromyIte A.monodromy.symm (j.val.val + 1 = W.length) _ _ x).symm)
  miss := miss

end OccurrenceLifts

end P2505_13412.BoundQuiver
