import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R1.H2.R3
-- Upstream file: reductions/Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R1.H2.R3.lean

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R3.H1
  intro p e
  have hm : p ^ e % 3 = (p % 3) ^ e % 3 := Nat.pow_mod p e 3
  have h4 : ∀ s : ℕ, 4 ^ s % 3 = 1 := fun s => by
    rw [Nat.pow_mod, Nat.one_pow]
  have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have he : ∀ s : ℕ, 2 ^ (2 * s) % 3 = 1 := fun s => by
    rw [pow_mul, h22, h4]
  have ho : ∀ s : ℕ, 2 ^ (2 * s + 1) % 3 = 2 := fun s => by
    rw [pow_succ, Nat.mul_mod, he]
  refine ⟨?_, ?_⟩
  · rintro ⟨h2, s, rfl⟩
    rw [h2, ho] at hm
    omega
  · rintro (h1 | ⟨h2, s, rfl⟩)
    · rw [h1, Nat.one_pow] at hm
      omega
    · rw [← two_mul] at hm ⊢
      rw [h2, he] at hm
      omega
