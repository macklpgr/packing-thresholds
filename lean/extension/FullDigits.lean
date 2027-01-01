import DigitCompletion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Section 6. Near-optimal integer digit graphs on arbitrarily large full radices. -/

noncomputable section
namespace Packing
open Finset Real

def realSlopes (T : Finset ℤ) : Finset ℝ := T.image (fun t : ℤ => (t : ℝ))

/-- The function outside the alphabet has no effect on the claim. -/
def DigitGraph (T : Finset ℤ) (B : ℕ) (b : ℝ) (g : ℤ → ℤ) : Prop :=
  g 0 = 0 ∧ (∀ i ∈ alphabet B, g i ∈ alphabet B) ∧
    ∀ t ∈ T, (digitCount B g t : ℝ) ≤ (B : ℝ) ^ b

private lemma absorb_linear {D M k C : ℕ} {b : ℝ} (hd : 1 < D) (hm : 0 < M)
    (hk : 2 * (C : ℝ) ≤ k * (log D * b - log M)^2)
    (hr : log M / log D < b) :
    ((M:ℝ)^k * (C*k) + 1) ≤ ((D:ℝ)^k) ^ b := by
  let δ := log D * b - log M
  have hd' : 1 < (D : ℝ) := by exact_mod_cast hd
  have hδ : 0 < δ := sub_pos.mpr (by rw [mul_comm]; exact (div_lt_iff₀ (log_pos hd')).mp hr)
  have he : (C:ℝ)*k+1 ≤ exp ((k:ℝ)*δ) := by
    apply le_trans _ (quadratic_le_exp_of_nonneg (by positivity))
    change 2 * (C:ℝ) ≤ k * δ^2 at hk
    linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg k),
      show (0:ℝ) ≤ k * δ by positivity]
  have hm' : 1 ≤ (M:ℝ)^k := one_le_pow₀ (by exact_mod_cast hm)
  calc
    _ ≤ (M:ℝ)^k * (C*k+1) := by linarith
    _ ≤ (M:ℝ)^k * exp ((k:ℝ)*δ) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [rpow_def_of_pos (by positivity), log_pow,
        show (M:ℝ)^k = exp ((k:ℝ)*log M) by rw [exp_natCast_mul, exp_log (by positivity)],
        ← exp_add]
      unfold δ
      ring_nf

/-- The finite-to-digit step for *any* starting configuration and any strict slack. -/
theorem cloud_to_digits (T : Finset ℤ) (P : Cloud) (hd : 1 < inputs P)
    {M : ℕ} (hm : 0 < M) (hout : ∀ t ∈ T, outputs P t ≤ M)
    {b : ℝ} (hr : log M / log (inputs P) < b) (N : ℕ) :
    ∃ B : ℕ, N < B ∧ ∃ g : ℤ → ℤ, DigitGraph T B b g := by
  let D := inputs P
  obtain ⟨L,hL⟩ := exists_nat_gt (36 * log D)
  let C := T.sup fun t => (corrections t).card^2 * L
  have hd' : 1 < (D : ℝ) := by exact_mod_cast hd
  have hδ : 0 < log D * b - log M :=
    sub_pos.mpr (by rw [mul_comm]; exact (div_lt_iff₀ (log_pos hd')).mp hr)
  obtain ⟨m,hm'⟩ := exists_nat_gt (2 * (C:ℝ) / (log D * b - log M)^2)
  let k := m + N + 1
  have hk : 0 < k := by unfold k; omega
  have hbig : 2 * (C:ℝ) ≤ k * (log D * b - log M)^2 := by
    apply (div_le_iff₀ (by positivity)).mp
    exact hm'.le.trans (by exact_mod_cast (show m ≤ k by unfold k; omega))
  have hb : N < D^k := by
    have hlo : k < D^k := Nat.lt_pow_self hd
    exact lt_trans (by unfold k; omega) hlo
  have ht : 36 * log (↑(D^k) : ℝ) < ↑(L*k) := by
    rw [Nat.cast_pow, log_pow, Nat.cast_mul]
    linarith only [mul_lt_mul_of_pos_right hL (by positivity : (0:ℝ) < k)]
  obtain ⟨Q, hQ, hq⟩ := cloud_power P k
  obtain ⟨g, h0, hg, hcount⟩ := complete_cloud Q hQ (Nat.zero_le N |>.trans_lt hb) ht
  refine ⟨D^k, hb, g, h0, hg, fun t h => ?_⟩
  have hu : digitCount (D^k) g t ≤ M^k * (C*k) + 1 := by
    apply (hcount t).trans
    apply Nat.succ_le_succ
    apply Nat.mul_le_mul ((hq t).trans (Nat.pow_le_pow_left (hout t h) _))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right k (le_sup (f := fun s => (corrections s).card^2 * L) h)
  rw [Nat.cast_pow]
  exact le_trans (by exact_mod_cast hu) (absorb_linear hd hm hbig hr)

/-- Section 6, Lemma 2. All digits, including zero, are assigned heights. -/
theorem full_digits (T : Finset ℤ) (hne : T.Nonempty) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ B : ℕ, N < B ∧ ∃ g : ℤ → ℤ, DigitGraph T B (finiteExponent (realSlopes T) + ε) g := by
  let S := realSlopes T
  have hs : (ratios S).Nonempty := by
    obtain ⟨P, hp, _, _⟩ := line_cloud 0
    exact ⟨_, P, by omega, rfl⟩
  obtain ⟨_, ⟨P, hd, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hs
    (show finiteExponent S < finiteExponent S + ε from lt_add_of_pos_right _ hε)
  obtain ⟨t, ht⟩ := hne
  have hm : 0 < S.sup (outputs P) :=
    (outputs_pos hd (t:ℝ)).trans_le (le_sup (mem_image_of_mem _ ht))
  exact cloud_to_digits T P hd hm (fun _ h => le_sup (mem_image_of_mem _ h)) hr N

#print axioms cloud_to_digits
#print axioms full_digits
end Packing
