import FullDigits

/-! Choosing a single sequence of radices and comparing its prefix counts with
dyadic precision. No regularity of a graph is assumed in these estimates. -/

noncomputable section
namespace Packing
open Real Filter

structure RadixPath where
  B : ℕ → ℕ
  g : ℕ → ℤ → ℤ
  large : ∀ n, 1 < B n
  slow : ∃ C : ℕ, 1 ≤ C ∧ ∀ n, B n ≤ n + C
  maps : ∀ n i, i ∈ alphabet (B n) → g n i ∈ alphabet (B n)
  zero : ∀ n, g n 0 = 0

namespace RadixPath

def Efficient (r : RadixPath) (T : Finset ℤ) (d : ℝ) : Prop :=
  ∀ a > d, ∀ᶠ n in atTop, DigitGraph T (r.B n) a (r.g n)

theorem schedule (T : Finset ℤ) (hne : T.Nonempty) :
    ∃ r : RadixPath, r.Efficient T (finiteExponent (realSlopes T)) := by
  let d := finiteExponent (realSlopes T)
  have hd (j : ℕ) := full_digits T hne (ε := 1 / ((j:ℝ)+1)) (by positivity) 1
  choose B hB g hg using hd
  let idx := fun n : ℕ => Nat.findGreatest (fun j => B j ≤ n + B 0) n
  have hi (n : ℕ) : B (idx n) ≤ n + B 0 :=
    Nat.findGreatest_spec (P := fun j => B j ≤ n + B 0) (Nat.zero_le n) (Nat.le_add_left _ _)
  let r : RadixPath := ⟨fun n => B (idx n), fun n => g (idx n), fun _ => hB _,
    ⟨B 0,(hB 0).le,hi⟩, fun n => (hg (idx n)).2.1, fun n => (hg (idx n)).1⟩
  refine ⟨r, fun a ha => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
  filter_upwards [eventually_ge_atTop (max j (B j))] with n hn
  have hij : j ≤ idx n := Nat.le_findGreatest (by omega) (by omega)
  have hc : d + 1 / ((idx n:ℝ)+1) ≤ a := by
    have hh := one_div_le_one_div_of_le (by positivity : (0:ℝ) < j+1)
      (show (j:ℝ)+1 ≤ idx n+1 by exact_mod_cast Nat.succ_le_succ hij)
    unfold d
    linarith
  refine ⟨r.zero n, r.maps n, fun t ht => ?_⟩
  exact ((hg (idx n)).2.2 t ht).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast (hB (idx n)).le) hc)

variable (r : RadixPath)

def scale : ℕ → ℝ
  | 0 => 1
  | n+1 => r.B n * scale n

lemma scale_lower (n : ℕ) : (2:ℝ)^n ≤ r.scale n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [scale, pow_succ']
    exact mul_le_mul (by exact_mod_cast (show 2 ≤ r.B n from r.large n)) ih
      (by positivity) (by positivity)

lemma scale_pos (n : ℕ) : 0 < r.scale n :=
  lt_of_lt_of_le (by positivity) (r.scale_lower n)

def count (t : ℤ) : ℕ → ℝ
  | 0 => 1
  | n+1 => count t n * digitCount (r.B n) (r.g n) t

lemma count_nonneg (t : ℤ) (n : ℕ) : 0 ≤ r.count t n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count]; exact mul_nonneg ih (Nat.cast_nonneg _)

lemma count_bound {T : Finset ℤ} {d a : ℝ} (he : r.Efficient T d)
    (ha : d < a) {t : ℤ} (ht : t ∈ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, r.count t n ≤ C * exp (a * log (r.scale n)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he a ha)
  let f := fun n => r.count t n / exp (a * log (r.scale n))
  obtain ⟨m,_,hm⟩ := (Finset.range (N+1)).exists_max_image f
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have h0 : 0 ≤ f m := div_nonneg (r.count_nonneg ..) (exp_pos _).le
  have hbase (n : ℕ) (hn : n ≤ N) :
      r.count t n ≤ (f m + 1) * exp (a * log (r.scale n)) :=
    (div_le_iff₀ (exp_pos _)).mp ((hm n (Finset.mem_range.mpr (by omega))).trans (by linarith))
  refine ⟨f m + 1, by positivity, fun n => ?_⟩
  induction n with
  | zero => exact hbase 0 (Nat.zero_le _)
  | succ n ih =>
    by_cases hn : n < N
    · exact hbase _ hn
    have h := (hN n (le_of_not_gt hn)).2.2 t ht
    have hb : (0:ℝ) < r.B n := by exact_mod_cast (Nat.zero_lt_one.trans (r.large n))
    rw [rpow_def_of_pos hb, mul_comm] at h
    rw [count, scale, log_mul hb.ne' (r.scale_pos _).ne', mul_add, add_comm (a * _), exp_add,
      ← mul_assoc]
    exact mul_le_mul ih h (by positivity) (by positivity)

/-- A radix boundary at or just beyond the dyadic mesh. -/
lemma cross (C : ℕ) (hc : 1 ≤ C) (hs : ∀ n, r.B n ≤ n + C) (k : ℕ) :
    ∃ n : ℕ, 2^k ≤ r.scale n ∧ r.scale n ≤ ((k:ℝ)+C)*2^k := by
  have hex : ∃ n : ℕ, 2^k ≤ r.scale n := ⟨k, r.scale_lower k⟩
  let n := Nat.find hex
  have hn : n ≤ k := Nat.find_min' hex (r.scale_lower k)
  refine ⟨n, Nat.find_spec hex, ?_⟩
  have hprev : ∀ m < n, r.scale m < 2^k := fun m hm => lt_of_not_ge (Nat.find_min hex hm)
  clear_value n
  cases n with
  | zero =>
    rw [scale]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ k+C by omega))
      (one_le_pow₀ (by norm_num))
  | succ m =>
    rw [scale]
    exact mul_le_mul (by exact_mod_cast (show r.B m ≤ k+C by have := hs m; omega))
      (hprev m (by omega)).le (r.scale_pos _).le (by positivity)

lemma dyadic_count {T : Finset ℤ} {d b : ℝ} (he : r.Efficient T d)
    (hd : 0 ≤ d) (hb : d < b) {t : ℤ} (ht : t ∈ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ n : ℕ, 2^k ≤ r.scale n ∧
      r.count t n ≤ C * exp (b * rate k) := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨L,hL,hl⟩ := r.count_bound he ha ht
  obtain ⟨M,hM,hs⟩ := r.slow
  let δ := (b-a) * log 2 / a
  have ha' := hd.trans_lt ha
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hab) (log_pos (by norm_num))) ha'
  let W := (M:ℝ) + 1/δ
  have hw : 0 < W := by unfold W; positivity
  refine ⟨L * exp (a * log W), by positivity, fun k => ?_⟩
  obtain ⟨n,hn,hn'⟩ := r.cross M hM hs k
  refine ⟨n, hn, (hl n).trans ?_⟩
  have hu : (k:ℝ)+M ≤ W * exp (δ*k) := by
    have he : 1 ≤ exp (δ*k) := one_le_exp_iff.mpr (by positivity)
    have hj : (k:ℝ) ≤ (1/δ) * exp (δ*k) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (le_div_iff₀ hδ).mpr (by linarith [add_one_le_exp (δ*k)])
    unfold W
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) M)]
  have hlog := log_le_log (r.scale_pos n)
    (hn'.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
  rw [log_mul (by positivity) (by positivity), log_mul hw.ne' (exp_pos _).ne',
    log_exp, log_pow] at hlog
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hL.le
  apply exp_le_exp.mpr
  have hde : δ * a = (b-a) * log 2 := div_mul_cancel₀ _ ha'.ne'
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left hlog ha'.le, congrArg (fun x => x * (k:ℝ)) hde]

end RadixPath
end Packing
