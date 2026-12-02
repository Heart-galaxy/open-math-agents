import OMAStatements.S_oeis_a025757

-- The previous proof of Mathar's recurrence is credited to @ivillar.

namespace A025757Aux

open PowerSeries

/-- The derivative multiplied by `1 - 16 * X`, plus a constant multiple of the input. -/
private noncomputable def shiftedDerivative (c : ℚ) (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (1 - C 16 * X) * derivative ℚ F + C c * F

private lemma shifted_add (c : ℚ) (F H : ℚ⟦X⟧) :
    shiftedDerivative c (F + H) = shiftedDerivative c F + shiftedDerivative c H := by
  simp only [shiftedDerivative, map_add]
  ring

private lemma shifted_sub (c : ℚ) (F H : ℚ⟦X⟧) :
    shiftedDerivative c (F - H) = shiftedDerivative c F - shiftedDerivative c H := by
  simp only [shiftedDerivative, map_sub]
  ring

private lemma shifted_C_mul (c r : ℚ) (F : ℚ⟦X⟧) :
    shiftedDerivative c (C r * F) = C r * shiftedDerivative c F := by
  simp only [shiftedDerivative, Derivation.leibniz, derivative_C, smul_eq_mul, mul_zero,
    add_zero]
  ring

private lemma shifted_C (c r : ℚ) : shiftedDerivative c (C r) = C (c * r) := by
  simp [shiftedDerivative]

private lemma four_ne_zero : (4 : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have hc := congrArg (constantCoeff (R := ℚ)) h
  simp only [map_ofNat, map_zero] at hc
  norm_num at hc

private lemma root_derivative (T : ℚ⟦X⟧) (hT : T ^ 4 = 1 - 16 * X) (hT0 : coeff 0 T = 1) :
    (1 - C 16 * X) * derivative ℚ T = -4 * T := by
  have hne : T ≠ 0 := by
    intro hz
    simp [hz] at hT0
  have h := congrArg (derivative ℚ) hT
  change derivative ℚ (T ^ 4) = derivative ℚ (1 - C 16 * X) at h
  simp only [derivative_pow, map_sub, derivative_one, Derivation.leibniz, derivative_C,
    derivative_X, smul_eq_mul, mul_one, mul_zero, add_zero, zero_sub] at h
  apply mul_left_cancel₀ (mul_ne_zero four_ne_zero (pow_ne_zero 3 hne))
  rw [show (1 - C 16 * X : ℚ⟦X⟧) = T ^ 4 by simpa only [map_ofNat] using hT.symm]
  simp only [map_ofNat, Nat.cast_ofNat, Nat.reduceSub] at h
  linear_combination T ^ 4 * h

private lemma shifted_pow (T : ℚ⟦X⟧)
    (h : (1 - C 16 * X) * derivative ℚ T = -4 * T) (j : ℕ) (c : ℚ) :
    shiftedDerivative c (T ^ j) = C (c - 4 * j) * T ^ j := by
  cases j with
  | zero => simp [shiftedDerivative]
  | succ j =>
    simp only [shiftedDerivative, derivative_pow, Nat.succ_sub_one]
    calc
      _ = (↑j.succ * T ^ j) * ((1 - C 16 * X) * derivative ℚ T) + C c * T ^ j.succ := by
        simp only [Nat.cast_succ, pow_succ]
        ring
      _ = _ := by
        rw [h, pow_succ]
        simp only [map_sub, map_mul, map_ofNat, map_natCast]
        ring

/-- The product of the three operators kills the nonconstant powers of the fourth root. -/
private lemma annihilation (T G : ℚ⟦X⟧) (hT : T ^ 4 = 1 - 16 * X) (hT0 : coeff 0 T = 1)
    (hG : G * (3 + T) = 4) :
    shiftedDerivative 4 (shiftedDerivative 8 (shiftedDerivative 12 ((C 20 + C 4 * X) * G))) =
      C 10368 := by
  have hne : (3 + T : ℚ⟦X⟧) ≠ 0 := by
    intro hz
    have h := hG
    rw [hz, mul_zero] at h
    exact four_ne_zero h.symm
  have hF : (C 20 + C 4 * X) * G = C 27 - C 9 * T ^ 1 + C 3 * T ^ 2 - T ^ 3 := by
    apply mul_right_cancel₀ hne
    rw [mul_assoc, hG]
    simp only [map_ofNat, pow_one]
    linear_combination hT
  rw [hF]
  simp only [shifted_sub, shifted_add, shifted_C_mul, shifted_C, shifted_pow T (root_derivative T hT hT0)]
  norm_num

private lemma coeff_shifted (c : ℚ) (F : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (shiftedDerivative c F) =
      ((n : ℚ) + 1 + 1) * coeff (n + 1 + 1) F + (c - 16 * ((n : ℚ) + 1)) * coeff (n + 1) F := by
  simp only [shiftedDerivative, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
  ring

private lemma coeff_filtered (G : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((C 20 + C 4 * X) * G) = 20 * coeff (n + 1) G + 4 * coeff n G := by
  simp only [add_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul]

end A025757Aux

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a025757.main := by
  intro T G hT hT0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 := ⟨n - 4, by omega⟩
  change _ * coeff (m + 1 + 1 + 1 + 1) G + _ * coeff (m + 1 + 1 + 1) G +
    _ * coeff (m + 1 + 1) G + _ * coeff (m + 1) G + _ * coeff m G = 0
  have h := congrArg (coeff (m + 1)) (A025757Aux.annihilation T G hT hT0 hG)
  simp only [A025757Aux.coeff_shifted, A025757Aux.coeff_filtered, coeff_C, Nat.add_one_ne_zero,
    if_false, Nat.cast_add, Nat.cast_one] at h
  push_cast
  linear_combination (1 / 4 : ℚ) * h
