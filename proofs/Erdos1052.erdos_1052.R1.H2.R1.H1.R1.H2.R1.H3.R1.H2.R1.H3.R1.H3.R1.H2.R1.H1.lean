import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1
-- (reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.lean, problem Erdos1052.erdos_1052).
-- For each listed t the number p = 2 * t + 1 is a prime congruent to 2 mod 3 that divides 1 + 5 ^ t,
-- and 1 + 5 ^ t divides 1 + 5 ^ (t * m) for every odd m.

namespace OMA.P_Erdos1052_fiveorder_large

-- 1 + 5 ^ t divides 1 + 5 ^ (t * m) for odd m.
lemma lift (t k p : ℕ) (h : p ∣ 1 + 5 ^ t) : p ∣ 1 + 5 ^ (t * (2 * k + 1)) := by
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have h2 := hodd.nat_add_dvd_pow_add_pow (5 ^ t) 1
  rw [one_pow, ← pow_mul, add_comm (5 ^ t) 1, add_comm (5 ^ (t * (2 * k + 1))) 1] at h2
  exact h.trans h2

-- The witnesses: p = 2 * t + 1, and 5 ^ t is -1 modulo p.
lemma d183296 : 366593 ∣ 1 + 5 ^ 183296 := by decide +kernel

lemma d214016 : 428033 ∣ 1 + 5 ^ 214016 := by decide +kernel

lemma d232448 : 464897 ∣ 1 + 5 ^ 232448 := by decide +kernel

lemma d278528 : 557057 ∣ 1 + 5 ^ 278528 := by decide +kernel

lemma d324608 : 649217 ∣ 1 + 5 ^ 324608 := by decide +kernel

lemma d398336 : 796673 ∣ 1 + 5 ^ 398336 := by decide +kernel

lemma d416768 : 833537 ∣ 1 + 5 ^ 416768 := by decide +kernel

lemma d429056 : 858113 ∣ 1 + 5 ^ 429056 := by decide +kernel

theorem step : ∀ t ∈ ({183296, 214016, 232448, 278528, 324608, 398336, 416768, 429056} : Finset ℕ), ∀ k : ℕ,
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 5 ^ (t * (2 * k + 1)) ∧ p % 3 = 2 := by
  intro t ht k
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h | h | h | h | h <;> subst h
  · exact ⟨366593, by norm_num, by norm_num, lift _ k _ d183296, by norm_num⟩
  · exact ⟨428033, by norm_num, by norm_num, lift _ k _ d214016, by norm_num⟩
  · exact ⟨464897, by norm_num, by norm_num, lift _ k _ d232448, by norm_num⟩
  · exact ⟨557057, by norm_num, by norm_num, lift _ k _ d278528, by norm_num⟩
  · exact ⟨649217, by norm_num, by norm_num, lift _ k _ d324608, by norm_num⟩
  · exact ⟨796673, by norm_num, by norm_num, lift _ k _ d398336, by norm_num⟩
  · exact ⟨833537, by norm_num, by norm_num, lift _ k _ d416768, by norm_num⟩
  · exact ⟨858113, by norm_num, by norm_num, lift _ k _ d429056, by norm_num⟩

end OMA.P_Erdos1052_fiveorder_large

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_fiveorder_large.step
