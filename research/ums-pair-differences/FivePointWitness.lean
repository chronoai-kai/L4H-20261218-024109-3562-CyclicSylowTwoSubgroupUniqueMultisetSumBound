import Mathlib

namespace Genkin

def fivePointWitness : Fin 5 → ZMod 28 := ![0, 1, 3, 7, 15]

theorem fivePointWitness_ums (k : Fin 5 → ℕ)
    (count : (∑ i, k i) = 5)
    (total : (∑ i, k i • fivePointWitness i) = ∑ i, fivePointWitness i) :
    ∀ i, k i = 1 := by
  have sizes : k 0 + k 1 + k 2 + k 3 + k 4 = 5 := by
    simpa only [Fin.sum_univ_five] using count
  have rhs : (1 + (3 + (7 + 15)) : ZMod 28) = 26 := by decide
  have congruence :
      ((k 1 : ZMod 28) + (k 2 : ZMod 28) * 3 + (k 3 : ZMod 28) * 7 +
        (k 4 : ZMod 28) * 15) = 26 := by
    simpa [Fin.sum_univ_five, fivePointWitness, nsmul_eq_mul, add_assoc, rhs] using total
  have castEq : ((k 1 + k 2 * 3 + k 3 * 7 + k 4 * 15 : ℕ) : ZMod 28) =
      ((26 : ℕ) : ZMod 28) := by exact_mod_cast congruence
  have simplified : (k 1 + k 2 * 3 + k 3 * 7 + k 4 * 15) % 28 = 26 := by
    have values := congrArg ZMod.val castEq
    rw [ZMod.val_natCast, ZMod.val_natCast] at values
    exact values
  have fourthBound : k 3 ≤ 5 := by omega
  have fifthBound : k 4 ≤ 5 := by omega
  have coordinates : k 0 = 1 ∧ k 1 = 1 ∧ k 2 = 1 ∧ k 3 = 1 ∧ k 4 = 1 := by
    interval_cases k 4 <;> interval_cases k 3 <;> omega
  intro i
  fin_cases i
  · exact coordinates.1
  · exact coordinates.2.1
  · exact coordinates.2.2.1
  · exact coordinates.2.2.2.1
  · exact coordinates.2.2.2.2

end Genkin

#print axioms Genkin.fivePointWitness_ums
