import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H1.R2
-- Upstream file: reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H1.R2.lean

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H1_R2.H1
  intro q e a S hq ha hS h
  have hS0 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have hS1 : ∀ p ∈ S, 1 + p ≠ 0 := fun p _ => by omega
  have hq2 : ¬ 2 ∣ q := by
    obtain ⟨k, rfl⟩ := hq
    omega
  have hq0 : q ^ e ≠ 0 := pow_ne_zero _ (by
    intro h0
    rw [h0] at hq2
    omega)
  have hP0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.2 hS0
  have hP1 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.2 hS1
  have hA0 : 1 + 2 ^ a ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)
  have hB0 : 1 + q ^ e ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)
  have hC0 : 2 ^ (a + 1) ≠ 0 := pow_ne_zero _ (by omega)
  have hodd : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ]
    omega
  have hqf : (q ^ e).factorization 2 = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hq2, smul_zero]
  have hPf : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod hS0, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨hpp, hp2⟩ := hS p hp
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 hd).symm)
  have hPf1 : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod hS1, Finsupp.finsetSum_apply]
  have hCf : (2 ^ (a + 1)).factorization 2 = a + 1 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self, smul_eq_mul, mul_one]
  have e1 : ((1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p))).factorization 2 =
      (2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)).factorization 2 := by
    rw [h]
  rw [Nat.factorization_mul (mul_ne_zero hA0 hB0) hP1, Nat.factorization_mul hA0 hB0,
    Nat.factorization_mul (mul_ne_zero hC0 hq0) hP0, Nat.factorization_mul hC0 hq0,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    hodd, hqf, hPf, hPf1, hCf] at e1
  omega
