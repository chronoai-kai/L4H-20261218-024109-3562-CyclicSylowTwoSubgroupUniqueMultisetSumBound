import PairDifferences

namespace GenkinPairDifferences

variable {n : ℕ} {G : Type*} [AddCommGroup G]

private def signedSum (g : Fin n → G) (z : Fin n → ℤ) : G := ∑ i, z i • g i

private theorem signedSum_eq_zero {g : Fin n → G} (unique : UniqueMultisetSums g)
    (z : Fin n → ℤ) (balanced : ∑ i, z i = 0) (lower : ∀ i, -1 ≤ z i)
    (weightedZero : signedSum g z = 0) : z = 0 := by
  let k (i : Fin n) : ℕ := (z i + 1).toNat
  have cast (i : Fin n) : (k i : ℤ) = z i + 1 :=
    Int.toNat_of_nonneg (by linarith [lower i])
  have total : ∑ i, k i = n := by
    exact_mod_cast (show ((∑ i, k i : ℕ) : ℤ) = (n : ℤ) by
      simp [cast, Finset.sum_add_distrib, balanced])
  have weighted : (∑ i, k i • g i) = ∑ i, g i := by
    simp only [← natCast_zsmul, cast, add_zsmul, one_zsmul, Finset.sum_add_distrib]
    rw [show (∑ i, z i • g i) = 0 from weightedZero, zero_add]
  funext i
  have hi := cast i
  rw [unique k total weighted i] at hi
  simp at hi ⊢
  omega

/-- The support determines a balanced signed relation at the nonzero involution up to sign. -/
theorem involutive_support_unique {g : Fin n → G} (unique : UniqueMultisetSums g)
    {t : G} (tNonzero : t ≠ 0) (tInvolutive : t + t = 0)
    (onlyInvolution : ∀ x : G, x ≠ 0 → x + x = 0 → x = t)
    (z w : Fin n → ℤ) (zBalanced : ∑ i, z i = 0) (wBalanced : ∑ i, w i = 0)
    (zBound : ∀ i, -1 ≤ z i ∧ z i ≤ 1) (wBound : ∀ i, -1 ≤ w i ∧ w i ≤ 1)
    (sameSupport : ∀ i, z i = 0 ↔ w i = 0)
    (zValue : (∑ i, z i • g i) = t) (wValue : (∑ i, w i • g i) = t) :
    z = w ∨ z = -w := by
  by_contra! distinct
  let agree (i : Fin n) : ℤ := if z i = w i then z i else 0
  let differ (i : Fin n) : ℤ := if z i = w i then 0 else z i
  have splitPlus (i : Fin n) : z i = agree i + differ i := by
    by_cases h : z i = w i <;> simp [agree, differ, h]
  have splitMinus (i : Fin n) : w i = agree i - differ i := by
    by_cases h : z i = w i
    · simp [agree, differ, h]
    · have zeroIff := sameSupport i
      have hz := zBound i
      have hw := wBound i
      simp [agree, differ, h]
      omega
  have sumPlus : (∑ i, agree i) + ∑ i, differ i = 0 := by
    rw [← Finset.sum_add_distrib]
    simpa only [← splitPlus] using zBalanced
  have sumMinus : (∑ i, agree i) - ∑ i, differ i = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [← splitMinus] using wBalanced
  have valuePlus : signedSum g agree + signedSum g differ = t := by
    simpa only [signedSum, splitPlus, add_zsmul, Finset.sum_add_distrib] using zValue
  have valueMinus : signedSum g agree - signedSum g differ = t := by
    unfold signedSum
    rw [← Finset.sum_sub_distrib]
    convert wValue using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [splitMinus, sub_zsmul]
    exact sub_eq_add_neg _ _
  have agreeValue : signedSum g agree = t := by
    apply onlyInvolution
    · intro h
      have zeroAgree := signedSum_eq_zero unique agree (by omega)
        (fun i => by dsimp [agree]; split_ifs <;> linarith [(zBound i).1]) h
      apply distinct.2
      funext i
      have hi : agree i = 0 := congrFun zeroAgree i
      simp only [Pi.neg_apply]
      linarith [splitPlus i, splitMinus i]
    · calc
        _ = (signedSum g agree + signedSum g differ) +
            (signedSum g agree - signedSum g differ) := by abel
        _ = 0 := by rw [valuePlus, valueMinus, tInvolutive]
  have differValue : signedSum g differ = t := by
    apply onlyInvolution
    · intro h
      have zeroDiffer := signedSum_eq_zero unique differ (by omega)
        (fun i => by dsimp [differ]; split_ifs <;> linarith [(zBound i).1]) h
      apply distinct.1
      funext i
      have hi : differ i = 0 := congrFun zeroDiffer i
      linarith [splitPlus i, splitMinus i]
    · calc
        _ = (signedSum g agree + signedSum g differ) -
            (signedSum g agree - signedSum g differ) := by abel
        _ = 0 := by rw [valuePlus, valueMinus, sub_self]
  rw [agreeValue, differValue, tInvolutive] at valuePlus
  exact tNonzero valuePlus.symm

theorem involutive_support_unique_cyclic_sylow_two [Fintype G]
    (P : Sylow 2 (Multiplicative G)) (cyclic : IsCyclic P.toSubgroup)
    {g : Fin n → G} (unique : UniqueMultisetSums g)
    {t : G} (tNonzero : t ≠ 0) (tInvolutive : t + t = 0)
    (z w : Fin n → ℤ) (zBalanced : ∑ i, z i = 0) (wBalanced : ∑ i, w i = 0)
    (zBound : ∀ i, -1 ≤ z i ∧ z i ≤ 1) (wBound : ∀ i, -1 ≤ w i ∧ w i ≤ 1)
    (sameSupport : ∀ i, z i = 0 ↔ w i = 0)
    (zValue : (∑ i, z i • g i) = t) (wValue : (∑ i, w i • g i) = t) :
    z = w ∨ z = -w :=
  involutive_support_unique unique tNonzero tInvolutive
    (fun x hx twoX => unique_nonzero_involution P cyclic x t hx tNonzero twoX tInvolutive)
    z w zBalanced wBalanced zBound wBound sameSupport zValue wValue

end GenkinPairDifferences

#print axioms GenkinPairDifferences.involutive_support_unique_cyclic_sylow_two
