import OMAStatements.S_oeis_a359559

-- Source: https://oeis.org/A359559
-- Proof reference: https://oeis.org/A359559/a359559.pdf, Corollaries 1 and 2
-- Credit: @Heart-galaxy

open scoped BigOperators Matrix

namespace OMA.S_oeis_a359559

private noncomputable def difference (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (if i = j then 1 else 0) - (if j.val + 1 = i.val then 1 else 0)

private theorem difference_det (n : ℕ) : (difference n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [difference]
  · intro i j hij
    change i.val < j.val at hij
    have hne : i ≠ j := Fin.ne_of_lt hij
    have hn : j.val + 1 ≠ i.val := by omega
    simp [difference, hne, hn]

private theorem difference_mul_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (j : Fin (n+1)) : (difference (n+1) * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply, difference]

private theorem difference_mul_succ {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin n) (j : Fin (n+1)) :
    (difference (n+1) * A) i.succ j = A i.succ j - A i.castSucc j := by
  have h (k : Fin (n+1)) : (k.val + 1 = i.succ.val) ↔ i.castSucc = k := by
    rw [← Fin.val_inj]
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [Matrix.mul_apply, difference, h, sub_mul, Finset.sum_sub_distrib]
  simp

private theorem mul_difference_transpose_zero {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (i : Fin (n+1)) :
    (A * (difference (n+1))ᵀ) i 0 = A i 0 := by
  change ((A * (difference (n+1))ᵀ)ᵀ) 0 i = A i 0
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact difference_mul_zero Aᵀ i

private theorem mul_difference_transpose_succ {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (i : Fin (n+1)) (j : Fin n) :
    (A * (difference (n+1))ᵀ) i j.succ = A i j.succ - A i j.castSucc := by
  change ((A * (difference (n+1))ᵀ)ᵀ) j.succ i = A i j.succ - A i j.castSucc
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact difference_mul_succ Aᵀ j i

private noncomputable def b : ℂ := 1 + Complex.I

private noncomputable def c : ℂ := Complex.I - 1

private noncomputable def r : ℂ := -Complex.I

private noncomputable def s : ℂ := (1 - Complex.I) / 4

private noncomputable def bInv : ℂ := (1 - Complex.I) / 2

private theorem b_add_c : b + c = 2 * Complex.I := by unfold b c; ring

private theorem b_mul_r : b * r = 1 - Complex.I := by
  unfold b r
  rw [mul_neg, add_mul, one_mul, Complex.I_mul_I]
  ring

private theorem b_r_add_c : b * r + c = 0 := by rw [b_mul_r]; unfold c; ring

private theorem const_equation : (b+c)*s + c/2 = Complex.I := by
  rw [b_add_c]
  unfold c s
  have h := Complex.I_sq
  linear_combination -(1/2:ℂ) * h

private theorem geometric_equation : bInv * r = bInv - 1 := by
  unfold bInv r
  have h := Complex.I_sq
  linear_combination (1/2:ℂ) * h

private theorem column_zero (i : ℕ) :
    entry i 0 = (if i=0 then b else 0) - Complex.I*((i:ℂ)+1) := by
  by_cases hi : i=0
  · subst i
    simp [entry, b]
  · simp [entry, hi]

private theorem column_difference (i j : ℕ) :
    entry i (j+1) - entry i j =
      (if i=j+1 then b else 0) + (if i+1=j+1 then c else 0) + Complex.I := by
  rcases (show i < j ∨ i = j ∨ i = j+1 ∨ j+1 < i by omega) with h|h|h|h
  · have h₁ : i ≠ j+1 := by omega
    have h₂ : i ≠ j := by omega
    have h₃ : i < j+1 := by omega
    simp [entry, h₁, h₂, h₃, h]
    ring
  · subst j
    simp [entry, c]
    ring
  · subst i
    simp [entry, b]
    ring
  · have h₁ : i ≠ j+1 := by omega
    have h₂ : i ≠ j := by omega
    have h₃ : ¬ i < j+1 := by omega
    have h₄ : ¬ i < j := by omega
    simp [entry, h₁,h₂,h₃,h₄]
    ring

private noncomputable def upperBidiagonal (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (if i.val = j.val then b else 0) + (if i.val+1 = j.val then c else 0)

private noncomputable def driveEntry (k : ℕ) (j : Fin 2) : ℂ :=
  if j=0 then -Complex.I * ((k:ℂ)+1) else Complex.I

private noncomputable def drive (N : ℕ) : Matrix (Fin N) (Fin 2) ℂ :=
  fun i j => driveEntry i.val j

private noncomputable def sample (N : ℕ) : Matrix (Fin 2) (Fin N) ℂ :=
  fun i j => if i=0 then (if j.val=0 then 1 else 0) else (if j.val=0 then 0 else 1)

/-- A single column-difference operation leaves an upper bidiagonal matrix
plus a product of rectangular matrices of inner dimension two. -/
private theorem column_factor (n : ℕ) :
    toeplitz (n+1) * (difference (n+1))ᵀ =
      upperBidiagonal (n+1) + drive (n+1) * sample (n+1) := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [mul_difference_transpose_zero]
    simp [toeplitz, Matrix.add_apply, Matrix.mul_apply, upperBidiagonal, drive, driveEntry,
      sample, column_zero, sub_eq_add_neg]
  · rw [mul_difference_transpose_succ]
    simp [toeplitz, Matrix.add_apply, Matrix.mul_apply, upperBidiagonal, drive, driveEntry,
      sample, Fin.sum_univ_two, column_difference]

private theorem upper_det (N : ℕ) : (upperBidiagonal N).det = b^N := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [upperBidiagonal]
  · intro i j hij
    change j.val < i.val at hij
    have hne : i.val ≠ j.val := by omega
    have hsup : i.val+1 ≠ j.val := by omega
    simp [upperBidiagonal, hne, hsup]

private noncomputable def w (N k : ℕ) : ℂ :=
  -(k:ℂ)/2 - s + ((N:ℂ)/2+s)*r^(N-k)

private noncomputable def u (N k : ℕ) : ℂ :=
  (1-r^(N-k))/2

private noncomputable def responseEntry (N k : ℕ) (j : Fin 2) : ℂ :=
  if j=0 then w N k else u N k

private noncomputable def response (N : ℕ) : Matrix (Fin N) (Fin 2) ℂ :=
  fun i j => responseEntry N i.val j

private theorem terminal_response (N : ℕ) (j : Fin 2) : responseEntry N N j = 0 := by
  by_cases hj : j=0 <;> simp [responseEntry, hj, w, u]
  ring

private theorem response_equation (N k : ℕ) (hk : k < N) (j : Fin 2) :
    b * responseEntry N k j + c * responseEntry N (k+1) j = driveEntry k j := by
  have hp : r^(N-k) = r^(N-(k+1))*r := by
    rw [show N-k=N-(k+1)+1 by omega, pow_succ]
  by_cases hj : j=0
  · simp only [responseEntry, driveEntry, if_pos hj, w, hp, Nat.cast_add, Nat.cast_one]
    calc
      _ = -(b+c)*(k:ℂ)/2 - ((b+c)*s+c/2) +
          ((N:ℂ)/2+s)*r^(N-(k+1))*(b*r+c) := by ring
      _ = _ := by rw [b_add_c, b_r_add_c]; rw [← b_add_c, const_equation, b_add_c]; ring
  · simp only [responseEntry, driveEntry, if_neg hj, u, hp]
    calc
      _ = (b+c)/2 - r^(N-(k+1))*(b*r+c)/2 := by ring
      _ = _ := by rw [b_add_c, b_r_add_c]; ring

private theorem upper_response (N : ℕ) :
    upperBidiagonal N * response N = drive N := by
  ext i j
  have he := response_equation N i.val i.isLt j
  by_cases hi : i.val+1 < N
  · let next : Fin N := ⟨i.val+1, hi⟩
    have hn (k : Fin N) : (i.val+1=k.val) ↔ next=k := by rw [← Fin.val_inj]
    simp only [Matrix.mul_apply, upperBidiagonal, add_mul, Finset.sum_add_distrib, hn, Fin.val_inj]
    simp [drive, response]
    exact he
  · have hlast : i.val+1=N := by have := i.isLt; omega
    have hne (k : Fin N) : i.val+1≠k.val := by have := k.isLt; omega
    simp [Matrix.mul_apply, upperBidiagonal, hne, drive, response, Fin.val_inj]
    rwa [hlast, terminal_response, mul_zero, add_zero] at he

private theorem geom_power_sum (m : ℕ) :
    (∑ j : Fin m, r^(m-j.val)) = (r-r^(m+1))*bInv := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right, ih, pow_succ r (m+1)]
    linear_combination (r^(m+1)) * geometric_equation

private theorem index_sum (m : ℕ) :
    (∑ j : Fin m, ((j.val:ℂ)+1)) = (m:ℂ)*((m:ℂ)+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

private theorem sample_first (m : ℕ) (j : Fin 2) :
    (sample (m+1) * response (m+1)) 0 j = responseEntry (m+1) 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [sample, response]

private theorem sample_rest (m : ℕ) (j : Fin 2) :
    (sample (m+1) * response (m+1)) 1 j =
      ∑ i : Fin m, responseEntry (m+1) (i.val+1) j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [sample, response]

private theorem rest_u (m : ℕ) :
    (∑ j : Fin m, u (m+1) (j.val+1)) = ((m:ℂ) - (r-r^(m+1))*bInv)/2 := by
  unfold u
  simp only [Nat.add_sub_add_right]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, geom_power_sum]
  simp

private theorem rest_w (m : ℕ) :
    (∑ j : Fin m, w (m+1) (j.val+1)) =
      -((m:ℂ)*((m:ℂ)+1)/2)/2 -(m:ℂ)*s +
        (((m:ℂ)+1)/2+s)*(r-r^(m+1))*bInv := by
  unfold w
  simp only [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, neg_div]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_div, index_sum, ← Finset.mul_sum, geom_power_sum]
  simp
  ring

private theorem small_determinant_algebra (N z : ℂ) :
    (1 + (-s + (N/2+s)*z)) * (1 + (N-1-(r-z)*bInv)/2) -
      (1-z)/2 * (-(N-1)*N/4 - (N-1)*s + (N/2+s)*(r-z)*bInv) =
        (N^2+(4+Complex.I)*N+4+4*Complex.I)/8 +
        ((N^2+(4-Complex.I)*N+4-4*Complex.I)/8)*z := by
  apply Complex.ext
  · norm_num [s,r,bInv,Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.mul_re,
      Complex.add_im,Complex.sub_im,Complex.neg_im,Complex.mul_im,Complex.div_re,Complex.div_im,
      Complex.normSq_apply, pow_two]
    ring
  · norm_num [s,r,bInv,Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.mul_re,
      Complex.add_im,Complex.sub_im,Complex.neg_im,Complex.mul_im,Complex.div_re,Complex.div_im,
      Complex.normSq_apply, pow_two]
    ring

private theorem small_det (m : ℕ) :
    (1 + sample (m+1) * response (m+1)).det =
      (((m+1:ℕ):ℂ)^2+(4+Complex.I)*((m+1:ℕ):ℂ)+4+4*Complex.I)/8 +
      ((((m+1:ℕ):ℂ)^2+(4-Complex.I)*((m+1:ℕ):ℂ)+4-4*Complex.I)/8)*r^(m+1) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1:Fin 2) ≠ 0), zero_add, sample_first, sample_rest]
  have hw (N k : ℕ) : responseEntry N k 0 = w N k := by simp [responseEntry]
  have hu (N k : ℕ) : responseEntry N k 1 = u N k := by simp [responseEntry]
  simp only [hw, hu, rest_w, rest_u]
  unfold w u
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.sub_zero, neg_zero, zero_div, zero_sub]
  convert small_determinant_algebra ((m:ℂ)+1) (r^(m+1)) using 1
  ring

private theorem determinant_closed (n : ℕ) :
    a n = (((n:ℂ)^2+(4+Complex.I)*(n:ℂ)+4+4*Complex.I)/8)*(1+Complex.I)^n +
      (((n:ℂ)^2+(4-Complex.I)*(n:ℂ)+4-4*Complex.I)/8)*(1-Complex.I)^n := by
  cases n with
  | zero =>
    simp only [a, Matrix.det_fin_zero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      pow_zero, mul_one, add_zero, zero_add]
    ring
  | succ m =>
    have hmul : toeplitz (m+1) * (difference (m+1))ᵀ =
        upperBidiagonal (m+1) * (1 + response (m+1)*sample (m+1)) := by
      rw [column_factor, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, upper_response]
    have hdet : a (m+1) = (toeplitz (m+1) * (difference (m+1))ᵀ).det := by
      rw [a, Matrix.det_mul, Matrix.det_transpose, difference_det, mul_one]
    rw [hdet, hmul, Matrix.det_mul, upper_det, Matrix.det_one_add_mul_comm, small_det]
    rw [mul_add, mul_comm (b^(m+1)), mul_left_comm (b^(m+1)), ← mul_pow, b_mul_r]
    rfl

private noncomputable def closedTerm (j : ℂ) (n : ℕ) : ℂ :=
  (((n:ℂ)^2 + (4+j)*(n:ℂ) + 4 + 4*j)/8)*(1+j)^n

private theorem both_closed_terms (n : ℕ) : a n = closedTerm Complex.I n + closedTerm (-Complex.I) n := by
  rw [determinant_closed]
  unfold closedTerm
  ring

private noncomputable def recurrenceLhs (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  f (n+6) - 6*f (n+5) + 18*f (n+4) - 32*f (n+3) +
    36*f (n+2) - 24*f (n+1) + 8*f n

private theorem quadratic_exponential_recurrence (q A B C : ℂ) (h : q^2=2*q-2) (n : ℕ) :
    recurrenceLhs (fun k => (A*(k:ℂ)^2+B*(k:ℂ)+C)*q^k) n = 0 := by
  have h₃ : q^3=2*q-4 := by rw [show q^3=q^2*q by ring, h]; linear_combination 2*h
  have h₄ : q^4= -4 := by rw [show q^4=(q^2)^2 by ring, h]; linear_combination 4*h
  have h₅ : q^5= -4*q := by rw [show q^5=q^4*q by ring, h₄]
  have h₆ : q^6= -8*q+8 := by rw [show q^6=q^4*q^2 by ring, h₄,h]; ring
  simp only [recurrenceLhs, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, pow_add]
  rw [h₆,h₅,h₄,h₃,h]
  ring

private theorem closed_term_recurrence (j : ℂ) (hj : j^2= -1) (n : ℕ) :
    recurrenceLhs (closedTerm j) n = 0 := by
  have hq : (1+j)^2=2*(1+j)-2 := by linear_combination hj
  have hf : closedTerm j = fun k : ℕ =>
      ((1/8:ℂ)*(k:ℂ)^2+((4+j)/8)*(k:ℂ)+(4+4*j)/8)*(1+j)^k := by
    funext k
    unfold closedTerm
    ring
  rw [hf]
  exact quadratic_exponential_recurrence _ _ _ _ hq n

private theorem recurrence_formula (n : ℕ) (hn : 5 < n) :
    a n = 6*a (n-1) - 18*a (n-2) + 32*a (n-3) -
      36*a (n-4) + 24*a (n-5) - 8*a (n-6) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+6 := ⟨n-6, by omega⟩
  have hp := closed_term_recurrence Complex.I Complex.I_sq k
  have hm := closed_term_recurrence (-Complex.I) (by simp) k
  simp only [recurrenceLhs] at hp hm
  simp only [show k+6-1=k+5 by omega, show k+6-2=k+4 by omega,
    show k+6-3=k+3 by omega, show k+6-4=k+2 by omega,
    show k+6-5=k+1 by omega, Nat.add_sub_cancel]
  simp only [both_closed_terms]
  linear_combination hp+hm

private theorem initial_values :
    a 0=1 ∧ a 1=1 ∧ a 2= -3 ∧ a 3= -16 ∧ a 4= -36 ∧ a 5= -40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [determinant_closed] <;> apply Complex.ext <;>
    norm_num [Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.mul_re,
      Complex.add_im,Complex.sub_im,Complex.neg_im,Complex.mul_im,Complex.div_re,Complex.div_im,
      Complex.normSq_apply,pow_succ]


private theorem coeff_shifted_ogf (n i : ℕ) (q : ℂ) :
    PowerSeries.coeff n (((PowerSeries.C (R := ℂ)) q * (PowerSeries.X : PowerSeries ℂ)^i)*ogf) =
      if i ≤ n then q*a (n-i) else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hi : i ≤ n <;> simp [hi,ogf]

private theorem ordinary_formula :
    ogf = (1-5*(PowerSeries.X : PowerSeries ℂ)+9*(PowerSeries.X : PowerSeries ℂ)^2-12*(PowerSeries.X : PowerSeries ℂ)^3+10*(PowerSeries.X : PowerSeries ℂ)^4-4*(PowerSeries.X : PowerSeries ℂ)^5) *
      (((1-2*(PowerSeries.X : PowerSeries ℂ)+2*(PowerSeries.X : PowerSeries ℂ)^2)^3)⁻¹) := by
  let D := (1-2*(PowerSeries.X : PowerSeries ℂ)+2*(PowerSeries.X : PowerSeries ℂ)^2)^3
  let P := 1-5*(PowerSeries.X : PowerSeries ℂ)+9*(PowerSeries.X : PowerSeries ℂ)^2-12*(PowerSeries.X : PowerSeries ℂ)^3+10*(PowerSeries.X : PowerSeries ℂ)^4-4*(PowerSeries.X : PowerSeries ℂ)^5
  have hD : D = (PowerSeries.C (R := ℂ)) 1*(PowerSeries.X : PowerSeries ℂ)^0 - (PowerSeries.C (R := ℂ)) 6*(PowerSeries.X : PowerSeries ℂ)^1 + (PowerSeries.C (R := ℂ)) 18*(PowerSeries.X : PowerSeries ℂ)^2 - (PowerSeries.C (R := ℂ)) 32*(PowerSeries.X : PowerSeries ℂ)^3 +
      (PowerSeries.C (R := ℂ)) 36*(PowerSeries.X : PowerSeries ℂ)^4 - (PowerSeries.C (R := ℂ)) 24*(PowerSeries.X : PowerSeries ℂ)^5 + (PowerSeries.C (R := ℂ)) 8*(PowerSeries.X : PowerSeries ℂ)^6 := by
    simp [D, map_ofNat]
    ring
  have hP : P = (PowerSeries.C (R := ℂ)) 1*(PowerSeries.X : PowerSeries ℂ)^0 - (PowerSeries.C (R := ℂ)) 5*(PowerSeries.X : PowerSeries ℂ)^1 + (PowerSeries.C (R := ℂ)) 9*(PowerSeries.X : PowerSeries ℂ)^2 - (PowerSeries.C (R := ℂ)) 12*(PowerSeries.X : PowerSeries ℂ)^3 +
      (PowerSeries.C (R := ℂ)) 10*(PowerSeries.X : PowerSeries ℂ)^4 - (PowerSeries.C (R := ℂ)) 4*(PowerSeries.X : PowerSeries ℂ)^5 := by simp [P, map_ofNat]
  have hprod : D * ogf = P := by
    rw [hD, hP]
    ext n
    simp only [add_mul,sub_mul,map_add,map_sub,coeff_shifted_ogf,PowerSeries.coeff_C_mul_X_pow]
    by_cases hn : n ≤ 5
    · rcases initial_values with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
      interval_cases n <;> norm_num [h₀,h₁,h₂,h₃,h₄,h₅]
    · have hr := recurrence_formula n (by omega)
      simp [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
        show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega,
        show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
        show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega]
      linear_combination hr
  have hC : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
  change ogf = P * D⁻¹
  calc
    ogf = (D⁻¹*D)*ogf := by rw [PowerSeries.inv_mul_cancel D hC, one_mul]
    _ = P*D⁻¹ := by rw [mul_assoc,hprod,mul_comm]

private noncomputable def expAt (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale z (PowerSeries.exp ℂ)

private theorem coeff_exp_at (z : ℂ) (n : ℕ) :
    PowerSeries.coeff n (expAt z) = z^n/(n.factorial:ℂ) := by
  rw [expAt, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

private theorem factorial_shift_coeff (z : ℂ) (n k : ℕ) :
    PowerSeries.coeff n (((PowerSeries.C (R := ℂ)) (z^k)*(PowerSeries.X : PowerSeries ℂ)^k)*expAt z) =
      (n.descFactorial k:ℂ)*z^n/(n.factorial:ℂ) := by
  rw [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  by_cases hk : k ≤ n
  · rw [if_pos hk,coeff_exp_at,←mul_div_assoc,←pow_add,Nat.add_sub_of_le hk]
    have he : ((n-k).factorial:ℂ)*(n.descFactorial k:ℂ)=(n.factorial:ℂ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hk
    have h₁ : ((n-k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
    have h₂ : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    apply (div_eq_div_iff h₁ h₂).2
    linear_combination z^n * he.symm
  · rw [if_neg hk,mul_zero,Nat.descFactorial_of_lt (by omega : n < k)]
    simp

private theorem desc_two (n : ℕ) : (n.descFactorial 2:ℂ) = (n:ℂ)*((n:ℂ)-1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp [Nat.descFactorial_succ,Nat.cast_succ]
    ring

private theorem cast_constant_double (z : ℂ) :
    (2:PowerSeries ℂ)*(PowerSeries.C (R := ℂ)) z = (PowerSeries.C (R := ℂ)) (2*z) := by
  rw [map_mul, map_ofNat]

private noncomputable def termEgf (j : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => closedTerm j n / (n.factorial:ℂ)

private theorem term_egf (j : ℂ) (hj : j^2 = -1) :
    termEgf j = (PowerSeries.C (R := ℂ)) (1/4)*((PowerSeries.X : PowerSeries ℂ)+1)*(2+(PowerSeries.C (R := ℂ)) j*((PowerSeries.X : PowerSeries ℂ)+2))*expAt (1+j) := by
  let q := 1+j
  have h₁ : q^2=2*j := by dsimp [q]; linear_combination hj
  have h₂ : (5+j)*q=4+6*j := by dsimp [q]; linear_combination hj
  have hf : termEgf j = (PowerSeries.C (R := ℂ)) (1/8)*(
      (((PowerSeries.C (R := ℂ)) (q^2)*(PowerSeries.X : PowerSeries ℂ)^2)*expAt q) +
      (PowerSeries.C (R := ℂ)) (5+j)*(((PowerSeries.C (R := ℂ)) (q^1)*(PowerSeries.X : PowerSeries ℂ)^1)*expAt q) + (PowerSeries.C (R := ℂ)) (4+4*j)*expAt q) := by
    ext n
    rw [termEgf, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_add, map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      factorial_shift_coeff, factorial_shift_coeff, coeff_exp_at]
    simp only [desc_two, Nat.descFactorial_one, closedTerm, q]
    ring
  have hexpand :
      (PowerSeries.C (R := ℂ)) (q^2)*(PowerSeries.X : PowerSeries ℂ)^2 + (PowerSeries.C (R := ℂ)) (5+j)*((PowerSeries.C (R := ℂ)) (q^1)*(PowerSeries.X : PowerSeries ℂ)^1) + (PowerSeries.C (R := ℂ)) (4+4*j) =
        2*((PowerSeries.X : PowerSeries ℂ)+1)*(2+(PowerSeries.C (R := ℂ)) j*((PowerSeries.X : PowerSeries ℂ)+2)) := by
    rw [pow_one, pow_one, ← mul_assoc ((PowerSeries.C (R := ℂ)) (5+j)), ← map_mul, h₁, h₂]
    simp [map_mul, map_ofNat]
    ring
  rw [hf]
  calc
    _ = (PowerSeries.C (R := ℂ)) (1/8)*((PowerSeries.C (R := ℂ)) (q^2)*(PowerSeries.X : PowerSeries ℂ)^2 + (PowerSeries.C (R := ℂ)) (5+j)*((PowerSeries.C (R := ℂ)) (q^1)*(PowerSeries.X : PowerSeries ℂ)^1) + (PowerSeries.C (R := ℂ)) (4+4*j))*expAt q := by ring
    _ = ((2:PowerSeries ℂ)*(PowerSeries.C (R := ℂ)) (1/8))*((PowerSeries.X : PowerSeries ℂ)+1)*(2+(PowerSeries.C (R := ℂ)) j*((PowerSeries.X : PowerSeries ℂ)+2))*expAt q := by
      rw [hexpand]
      ring
    _ = _ := by rw [cast_constant_double, show (2:ℂ)*(1/8)=1/4 by norm_num]

private theorem imaginary_exp (j : ℂ) (hj : j^2 = -1) :
    expAt j = PowerSeries.cos ℂ + (PowerSeries.C (R := ℂ)) j * PowerSeries.sin ℂ := by
  ext n
  rw [coeff_exp_at,map_add,PowerSeries.coeff_C_mul]
  by_cases h : Even n
  · have hn : n=2*(n/2) := by have := Nat.even_iff.mp h; omega
    have hp : j^n=(-1:ℂ)^(n/2) := by conv_lhs => rw [hn,pow_mul,hj]
    simp [PowerSeries.cos,PowerSeries.sin,h,hp,map_div₀]
  · have ho := Nat.not_even_iff_odd.mp h
    have hn : n=2*(n/2)+1 := by have := Nat.odd_iff.mp ho; omega
    have hp : j^n=(-1:ℂ)^(n/2)*j := by conv_lhs => rw [hn,pow_succ,pow_mul,hj]
    simp [PowerSeries.cos,PowerSeries.sin,h,hp,map_div₀]
    ring

private theorem exp_sum_one (j : ℂ) :
    expAt (1+j) = PowerSeries.exp ℂ * expAt j := by
  rw [expAt,expAt,← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one]
  rfl

private theorem exponential_formula :
    egf = (PowerSeries.C (R := ℂ)) (1/2)*PowerSeries.exp ℂ*((PowerSeries.X : PowerSeries ℂ)+1)*
      (2*PowerSeries.cos ℂ - ((PowerSeries.X : PowerSeries ℂ)+2)*PowerSeries.sin ℂ) := by
  have hsum : egf = termEgf Complex.I + termEgf (-Complex.I) := by
    ext n
    simp [egf,termEgf,both_closed_terms,add_div]
  have hneg : (-Complex.I)^2= -1 := by simp
  have hsq : ((PowerSeries.C (R := ℂ)) Complex.I)^2= -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  rw [hsum,term_egf Complex.I Complex.I_sq,term_egf (-Complex.I) hneg]
  rw [exp_sum_one,exp_sum_one,imaginary_exp Complex.I Complex.I_sq,imaginary_exp (-Complex.I) hneg]
  simp only [map_neg]
  calc
    _ = (PowerSeries.C (R := ℂ)) (1/4)*PowerSeries.exp ℂ*((PowerSeries.X : PowerSeries ℂ)+1)*
        (4*PowerSeries.cos ℂ+2*((PowerSeries.C (R := ℂ)) Complex.I)^2*((PowerSeries.X : PowerSeries ℂ)+2)*PowerSeries.sin ℂ) := by ring
    _ = ((2:PowerSeries ℂ)*(PowerSeries.C (R := ℂ)) (1/4))*PowerSeries.exp ℂ*((PowerSeries.X : PowerSeries ℂ)+1)*
        (2*PowerSeries.cos ℂ-((PowerSeries.X : PowerSeries ℂ)+2)*PowerSeries.sin ℂ) := by rw [hsq]; ring
    _ = _ := by rw [cast_constant_double, show (2:ℂ)*(1/4)=1/2 by norm_num]

/-- The Toeplitz determinant formula, recurrence, and both generating-function identities. -/
private theorem solution_lemma :
    (∀ n : ℕ,
      a n = (((n:ℂ)^2+(4+Complex.I)*(n:ℂ)+4+4*Complex.I)/8)*(1+Complex.I)^n +
        (((n:ℂ)^2+(4-Complex.I)*(n:ℂ)+4-4*Complex.I)/8)*(1-Complex.I)^n) ∧
    (∀ n : ℕ, 5 < n →
      a n = 6*a (n-1) - 18*a (n-2) + 32*a (n-3) -
        36*a (n-4) + 24*a (n-5) - 8*a (n-6)) ∧
    (let X : PowerSeries ℂ := PowerSeries.X;
      ogf = (1-5*X+9*X^2-12*X^3+10*X^4-4*X^5)*(((1-2*X+2*X^2)^3)⁻¹)) ∧
    (let X : PowerSeries ℂ := PowerSeries.X;
      egf = PowerSeries.C (1/2 : ℂ)*PowerSeries.exp ℂ*(X+1)*
        (2*PowerSeries.cos ℂ-(X+2)*PowerSeries.sin ℂ)) := by
  exact ⟨determinant_closed,recurrence_formula,ordinary_formula,exponential_formula⟩

end OMA.S_oeis_a359559

theorem OMA.solution : type_of% @OMA.S_oeis_a359559.main := by
  exact OMA.S_oeis_a359559.solution_lemma
