import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7397 : (∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
    let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
    let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
    let F1 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - (1 : MvPolynomial (Fin n) R)))
    let F2 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - X v))
    (MvPolynomial.eval (fun _ : Fin n => (0 : R)) F2 =
      - (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
            if u.val < v.val ∧ adj u v = true then c u v else (0 : R)))) ∧
    (MvPolynomial.eval (fun _ : Fin n => (0 : R)) F1 =
      - (Finset.univ : Finset (Fin n)).sum (fun v : Fin n => q v)) ∧
    (F2 = C lam →
      (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) →
      lam = (0 : R)) ∧
    (F1 = C lam →
      (∀ u v : Fin n, u.val < v.val → adj u v = true → d u v u + d u v v = (0 : R)) →
      (∀ v : Fin n, q v +
        (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          if u.val < v.val ∧ adj u v = true then d u v v
          else if v.val < u.val ∧ adj v u = true then d v u v
          else (0 : R)) = (0 : R)) →
      lam = (0 : R))) := by
  intro R _ n adj hdiag hsym c d q lam
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    simp
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : u < v ∧ adj u v = true
    · simp [h.1, h.2, MvPolynomial.constantCoeff_X]
    · simp [h]
  ·
    simp
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : u < v ∧ adj u v = true
    · simp [h.1, h.2, MvPolynomial.constantCoeff_X]
    · simp [h]
  · intro hF2 hc
    have h := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) hF2
    simp only [MvPolynomial.eval_C] at h
    rw [← h]
    simp
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    by_cases hh : u < v ∧ adj u v = true
    · simp [hh.1, hh.2, MvPolynomial.constantCoeff_X, hc u v hh.1 hh.2]
    · simp [hh]
  · intro hF1 hd hq
    have h := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) hF1
    simp only [MvPolynomial.eval_C] at h
    rw [← h]
    simp
    have hedge : (∑ x : Fin n, ∑ x_1 : Fin n,
        MvPolynomial.constantCoeff
          (if x < x_1 ∧ adj x x_1 = true then
            (MvPolynomial.C (c x x_1) + ∑ w, MvPolynomial.C (d x x_1 w) * MvPolynomial.X w) *
              (MvPolynomial.X x ^ 2 + MvPolynomial.X x * MvPolynomial.X x_1 + MvPolynomial.X x_1 ^ 2)
          else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      apply Finset.sum_eq_zero
      intro v _
      by_cases hh : u < v ∧ adj u v = true
      · simp [hh.1, hh.2, MvPolynomial.constantCoeff_X]
      · simp [hh]
    rw [hedge, zero_add]
    have hsplit : ∀ v u : Fin n,
        (if u.val < v.val ∧ adj u v = true then d u v v
         else if v.val < u.val ∧ adj v u = true then d v u v
         else (0 : R))
        = (if u.val < v.val ∧ adj u v = true then d u v v else 0)
          + (if v.val < u.val ∧ adj v u = true then d v u v else 0) := by
      intro v u
      by_cases hA : u.val < v.val ∧ adj u v = true
      · have hB : ¬ (v.val < u.val ∧ adj v u = true) := by
          intro hB
          omega
        rw [if_pos hA, if_pos hA, if_neg hB, add_zero]
      · by_cases hB : v.val < u.val ∧ adj v u = true
        · rw [if_neg hA, if_neg hA, if_pos hB, zero_add]
        · rw [if_neg hA, if_neg hA, if_neg hB, add_zero]
    have hD1 : (∑ v : Fin n, ∑ u : Fin n,
        (if u.val < v.val ∧ adj u v = true then d u v v else 0))
        = (∑ u : Fin n, ∑ v : Fin n,
        (if u.val < v.val ∧ adj u v = true then d u v v else 0)) := by
      rw [Finset.sum_comm]
    have hD2 : (∑ v : Fin n, ∑ u : Fin n,
        (if v.val < u.val ∧ adj v u = true then d v u v else 0))
        = (∑ u : Fin n, ∑ v : Fin n,
        (if u.val < v.val ∧ adj u v = true then d u v u else 0)) := rfl
    have hD : (∑ v : Fin n, ∑ u : Fin n,
        (if u.val < v.val ∧ adj u v = true then d u v v
         else if v.val < u.val ∧ adj v u = true then d v u v
         else 0)) = 0 := by
      have hsplit' : (∑ v : Fin n, ∑ u : Fin n,
          (if u.val < v.val ∧ adj u v = true then d u v v
           else if v.val < u.val ∧ adj v u = true then d v u v
           else 0))
          = (∑ v : Fin n, ∑ u : Fin n,
          ((if u.val < v.val ∧ adj u v = true then d u v v else 0)
            + (if v.val < u.val ∧ adj v u = true then d v u v else 0))) := by
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro u _
        exact hsplit v u
      rw [hsplit']
      simp only [Finset.sum_add_distrib]
      rw [hD1, hD2]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro u _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro v _
      by_cases hA : u.val < v.val ∧ adj u v = true
      · rw [if_pos hA, if_pos hA]
        rw [add_comm]
        exact hd u v hA.1 hA.2
      · rw [if_neg hA, if_neg hA, add_zero]
    have hqsum : (∑ v : Fin n, q v) = 0 := by
      have hneg : (∑ v : Fin n, q v)
          = - (∑ v : Fin n, ∑ u : Fin n,
          (if u.val < v.val ∧ adj u v = true then d u v v
           else if v.val < u.val ∧ adj v u = true then d v u v
           else 0)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro v _
        exact eq_neg_of_add_eq_zero_left (hq v)
      rw [hneg, hD, neg_zero]
    rw [hqsum]
    simp
