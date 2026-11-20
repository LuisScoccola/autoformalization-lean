import Persistence.ExactClass
import Mathlib.Order.Preorder.Finite

open P2208_00300

namespace P2506_01828.LadderCertificate.WidthFour

variable {n : ℕ}

def row (S : ConvexSupport (Fin n × Fin 2)) (r : Fin 2) : Set (Fin n) :=
  { i | (i, r) ∈ S.set }

theorem row_interval (S : ConvexSupport (Fin n × Fin 2)) (r : Fin 2)
    (h : (row S r).Nonempty) : ∃ a b, row S r = Set.Icc a b ∧ a ≤ b := by
  classical
  obtain ⟨a, ha⟩ := (row S r).toFinite.exists_minimal h
  obtain ⟨b, hb⟩ := (row S r).toFinite.exists_maximal h
  have lower (x : Fin n) (hx : x ∈ row S r) : a ≤ x :=
    (le_total a x).elim id (ha.2 hx)
  have upper (x : Fin n) (hx : x ∈ row S r) : x ≤ b :=
    (le_total x b).elim id (hb.2 hx)
  refine ⟨a, b, Set.ext (fun x => ⟨fun hx => ⟨lower x hx, upper x hx⟩, ?_⟩), lower b hb.1⟩
  intro hx
  exact S.convex ha.1 hb.1 ⟨hx.1, le_rfl⟩ ⟨hx.2, le_rfl⟩

theorem rows_cross (S : ConvexSupport (Fin n × Fin 2))
    (connected : ∀ a b : S.set, Relation.ReflTransGen
      (fun x y : S.set => x.val ≤ y.val ∨ y.val ≤ x.val) a b)
    (h0 : (row S 0).Nonempty) (h1 : (row S 1).Nonempty) :
    ∃ i ∈ row S 0, ∃ j ∈ row S 1, i ≤ j := by
  classical
  by_contra! h
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h1
  let a : S.set := ⟨(i, 0), hi⟩
  let b : S.set := ⟨(j, 1), hj⟩
  have step (x y : S.set) (hx : x.val.2 = 0)
      (he : x.val ≤ y.val ∨ y.val ≤ x.val) : y.val.2 = 0 := by
    have hc : y.val.2 = 0 ∨ y.val.2 = 1 := by omega
    rcases hc with hzero | hone
    · exact hzero
    · exfalso
      have hl : x.val.1 ∈ row S 0 := by
        have hm := x.property
        change (x.val.1, x.val.2) ∈ S.set at hm
        simpa only [row, Set.mem_ofPred_eq, hx] using hm
      have hu : y.val.1 ∈ row S 1 := by
        have hm := y.property
        change (y.val.1, y.val.2) ∈ S.set at hm
        simpa only [row, Set.mem_ofPred_eq, hone] using hm
      rcases he with xy | yx
      · exact (h x.val.1 hl y.val.1 hu).not_ge xy.1
      · have hh := yx.2
        rw [hx, hone] at hh
        exact (by decide : ¬ (1 : Fin 2) ≤ 0) hh
  have hreach : ∀ z : S.set, Relation.ReflTransGen
      (fun x y : S.set => x.val ≤ y.val ∨ y.val ≤ x.val) a z → z.val.2 = 0 := by
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ he ih => exact step _ _ ih he
  exact (by decide : (1 : Fin 2) ≠ 0) (hreach b (connected a b))

theorem both_rows_shape (S : ConvexSupport (Fin n × Fin 2))
    (connected : ∀ a b : S.set, Relation.ReflTransGen
      (fun x y : S.set => x.val ≤ y.val ∨ y.val ≤ x.val) a b)
    (h0 : (row S 0).Nonempty) (h1 : (row S 1).Nonempty) :
    ∃ a b c d : Fin n, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
      row S 0 = Set.Icc b d ∧ row S 1 = Set.Icc a c := by
  obtain ⟨b, d, hbot, hbd⟩ := row_interval S 0 h0
  obtain ⟨a, c, htop, hac⟩ := row_interval S 1 h1
  obtain ⟨i, hi, j, hj, hij⟩ := rows_cross S connected h0 h1
  rw [hbot] at hi
  rw [htop] at hj
  have hbc := hi.1.trans (hij.trans hj.2)
  have hb : (b, (0 : Fin 2)) ∈ S.set := by
    change b ∈ row S 0
    rw [hbot]
    exact ⟨le_rfl, hbd⟩
  have hc : (c, (1 : Fin 2)) ∈ S.set := by
    change c ∈ row S 1
    rw [htop]
    exact ⟨hac, le_rfl⟩
  have hrs : (0 : Fin 2) ≤ 1 := by decide
  have hb' : b ∈ row S 1 :=
    S.convex hb hc ⟨le_rfl, hrs⟩ ⟨hbc, le_rfl⟩
  have hc' : c ∈ row S 0 :=
    S.convex hb hc ⟨hbc, le_rfl⟩ ⟨le_rfl, hrs⟩
  rw [htop] at hb'
  rw [hbot] at hc'
  exact ⟨a, b, c, d, hb'.1, hbc, hc'.2, hbot, htop⟩

end P2506_01828.LadderCertificate.WidthFour
