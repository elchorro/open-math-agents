import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R3
-- Upstream file: reductions/Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R3.lean

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R3.H1
  intro n p j hp
  have hd : 0 < p ^ j := Nat.pow_pos hp
  generalize p ^ j = d at hd ⊢
  have h1 : d * (n / d) + n % d = n := Nat.div_add_mod n d
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_assoc, Nat.mul_comm (n / d) d]
  omega
