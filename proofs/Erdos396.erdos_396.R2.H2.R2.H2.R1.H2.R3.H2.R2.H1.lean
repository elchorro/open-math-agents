import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H2.R2
-- Upstream file: reductions/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H2.R2.lean

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R2.H1
  intro n p j hp
  have hd : 0 < p ^ j := Nat.pow_pos hp
  generalize p ^ j = d at hd ⊢
  have h1 : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have h2 : n % d < d := Nat.mod_lt n hd
  have h3 : 2 * n / d < 2 * (n / d) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hd, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (n / d) d]
    omega
  omega
