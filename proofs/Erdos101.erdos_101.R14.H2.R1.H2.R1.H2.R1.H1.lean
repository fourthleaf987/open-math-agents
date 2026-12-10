import OMAReductions.R_Erdos101_erdos_101_R14_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R14.H2.R1.H2.R1.H2.R1.H1
-- Credit: @fourthleaf987

/-!
Reverse Markov averaging bound for `Erdos101.erdos_101.R14.H2.R1.H2.R1.H2.R1.H1`.

Split `I` into heavy indices `H = {i ∈ I | (c / 2) * M ≤ w i}` and light indices
`L = {i ∈ I | ¬ ((c / 2) * M ≤ w i)}`.
- Every `i ∈ H` has `w i ≤ M`, so `∑ i ∈ H, (w i : ℝ) ≤ H.card * M`.
- Every `i ∈ L` has `(w i : ℝ) < (c / 2) * M`, and `L.card ≤ I.card ≤ M^2`,
  so `∑ i ∈ L, (w i : ℝ) ≤ (c / 2) * M^3`.
Hence `c * M^3 ≤ H.card * M + (c / 2) * M^3`, and cancelling `M > 0` yields
`(c / 2) * M^2 ≤ H.card`.
-/

namespace OMA.Erdos101R14H2R1H2R1H2R1H1

open scoped Classical Finset BigOperators

theorem solution : OMA.R_Erdos101_erdos_101_R14_H2_R1_H2_R1_H2_R1.H1 := by
  intro c M I w hc hM hIcard hw hsum
  let P : (ℝ × ℝ) × (ℝ × ℝ) → Prop := fun i => (c / 2) * (M : ℝ) ≤ (w i : ℝ)
  let H := I.filter P
  let L := I.filter (fun i => ¬ P i)
  have hsplit : (∑ i ∈ H, (w i : ℝ)) + (∑ i ∈ L, (w i : ℝ)) = ∑ i ∈ I, (w i : ℝ) :=
    Finset.sum_filter_add_sum_filter_not I P (fun i => (w i : ℝ))
  have hH : ∑ i ∈ H, (w i : ℝ) ≤ (H.card : ℝ) * (M : ℝ) := by
    calc
      ∑ i ∈ H, (w i : ℝ) ≤ ∑ _i ∈ H, (M : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        exact_mod_cast hw i (Finset.mem_filter.mp hi).1
      _ = (H.card : ℝ) * (M : ℝ) := by simp
  have hL : ∑ i ∈ L, (w i : ℝ) ≤ (c / 2) * (M : ℝ) ^ 3 := by
    have hLsum : ∑ i ∈ L, (w i : ℝ) ≤ (L.card : ℝ) * ((c / 2) * (M : ℝ)) := by
      calc
        ∑ i ∈ L, (w i : ℝ) ≤ ∑ _i ∈ L, ((c / 2) * (M : ℝ)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hnot : ¬ ((c / 2) * (M : ℝ) ≤ (w i : ℝ)) := (Finset.mem_filter.mp hi).2
          linarith
        _ = (L.card : ℝ) * ((c / 2) * (M : ℝ)) := by simp
    have hLcard : (L.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hle : (L.card : ℝ) ≤ (I.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ I)
      exact hle.trans hIcard
    have hcM : 0 ≤ (c / 2) * (M : ℝ) := by positivity
    calc
      ∑ i ∈ L, (w i : ℝ) ≤ (L.card : ℝ) * ((c / 2) * (M : ℝ)) := hLsum
      _ ≤ (M : ℝ) ^ 2 * ((c / 2) * (M : ℝ)) := mul_le_mul_of_nonneg_right hLcard hcM
      _ = (c / 2) * (M : ℝ) ^ 3 := by ring
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmul : (c / 2) * (M : ℝ) ^ 2 * (M : ℝ) ≤ (H.card : ℝ) * (M : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_right hmul hMpos

end OMA.Erdos101R14H2R1H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.Erdos101R14H2R1H2R1H2R1H1.solution
