import Interpolation

/-! The stopping argument of Section 4, up to the estimate on the
probability of persistence. Expectations use the original uniform input. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Packing

def flag (p : Prop) : ℝ := if p then 1 else 0

def densityTest (E : Set ℝ) (n j : ℕ) : Bool :=
  decide (volume.real E / 2 ≤ 2^n * volume.real (E ∩ Ico (pt n j) (pt n (j+1))))

def Live (test : ℕ → ℕ → Bool) (n : ℕ) (x : ℝ) : Prop :=
  survives test n (D n x) = true

def direction (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

lemma direction_self (v : ℝ) : direction v * v = |v| := by
  unfold direction
  split
  · next h => rw [abs_of_nonneg h, one_mul]
  · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

lemma direction_le (v y : ℝ) : direction v * y ≤ |y| := by
  unfold direction
  split
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

variable (F : ℝ → ℝ) (test : ℕ → ℕ → Bool) (m : ℕ) (b : ℝ)

/-- No exit, and every slope from m through n has magnitude at least b
in the direction chosen by the slope at m. -/
def Persists (n : ℕ) (x : ℝ) : Prop :=
  Live test n x ∧ ∀ i, m ≤ i → i ≤ n →
    b ≤ direction (S F m x) * S F i x

def stake (n : ℕ) (x : ℝ) :=
  flag (Persists F test m b n x) * (direction (S F m x) * S F n x - b)

def weight (n : ℕ) (x : ℝ) :=
  flag (Persists F test m b n x) * direction (S F m x)

variable {F test m b} {n M : ℕ} {x y A : ℝ}

lemma live_prev (h : Live test (n+1) x) : Live test n x := by
  unfold Live at *
  rw [survives, parent, Bool.and_eq_true] at h
  exact h.1

lemma live_prefix (test : ℕ → ℕ → Bool) (n : ℕ) :
    Prefix n (fun x => flag (Live test n x)) := by
  intro x y he
  simp only [Live, he]

lemma persists_prefix (hm : m ≤ n) :
    Prefix n (fun x => flag (Persists F test m b n x)) := by
  intro x y he
  have eq (i : ℕ) (hi : i ≤ n) := (S_prefix F i).later hi he
  apply congrArg flag
  unfold Persists Live
  rw [he, eq m hm]
  exact propext (and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun _ => forall_congr' fun hi => by rw [eq i hi])

lemma stake_prefix (hm : m ≤ n) : Prefix n (stake F test m b n) :=
  (persists_prefix hm).pair (((S_prefix F m).later hm).pair (S_prefix F n)
    (fun s t => direction s * t - b)) (· * ·)

lemma weight_prefix (hm : m ≤ n) : Prefix n (weight F test m b n) :=
  (persists_prefix hm).pair ((S_prefix F m).later hm) (fun p s => p * direction s)

private lemma advance (h : Persists F test m b n x) (hl : Live test (n+1) x)
    (hs : b ≤ direction (S F m x) * S F (n+1) x) : Persists F test m b (n+1) x := by
  refine ⟨hl, fun i hi hi' => ?_⟩
  rcases Nat.eq_or_lt_of_le hi' with rfl | lt
  · exact hs
  · exact h.2 i hi (Nat.le_of_lt_succ lt)

private lemma stake_step (hb : 0 ≤ b) (hA : 0 ≤ A) (hs : |S F (n+1) x| ≤ A) :
    stake F test m b n x + weight F test m b n x * (S F (n+1) x - S F n x) ≤
    stake F test m b (n+1) x + A * (flag (Live test n x) - flag (Live test (n+1) x)) := by
  have hd := (direction_le (S F m x) (S F (n+1) x)).trans hs
  have eq : stake F test m b n x + weight F test m b n x * (S F (n+1) x - S F n x) =
      flag (Persists F test m b n x) * (direction (S F m x) * S F (n+1) x - b) := by
    unfold stake weight
    ring
  rw [eq, stake]
  by_cases hn : Persists F test m b n x
  · by_cases hl : Live test (n+1) x
    · by_cases hp : Persists F test m b (n+1) x
      · simp [flag, hn, hp, hn.1, hl]
      · have ht := lt_of_not_ge (fun h => hp (advance hn hl h))
        simp [flag, hn, hp, hn.1, hl, ht.le]
    · have hp : ¬ Persists F test m b (n+1) x := fun h => hl h.1
      simp only [flag, hn, hp, hn.1, hl, ↓reduceIte]
      linarith
  · have hp : ¬ Persists F test m b (n+1) x :=
      fun h => hn ⟨live_prev h.1, fun i hi hin => h.2 i hi (by omega)⟩
    have hu : flag (Live test (n+1) x) ≤ flag (Live test n x) := by
      by_cases hl : Live test (n+1) x
      · simp [flag, hl, live_prev hl]
      · by_cases hv : Live test n x <;> simp [flag, hl, hv]
    rw [show flag (Persists F test m b n x) = 0 by simp [flag, hn],
      show flag (Persists F test m b (n+1) x) = 0 by simp [flag, hp],
      zero_mul, zero_add]
    exact mul_nonneg hA (sub_nonneg.mpr hu)

def survival (test : ℕ → ℕ → Bool) (n : ℕ) := avg (fun x => flag (Live test n x))

private lemma avg_stake_step (hm : m ≤ n) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hs : ∀ x ∈ Ioo (0:ℝ) 1, |S F (n+1) x| ≤ A) :
    avg (stake F test m b n) ≤ avg (stake F test m b (n+1)) +
      A * (survival test n - survival test (n+1)) := by
  have ha := (stake_prefix (F := F) (test := test) (b := b) hm).integrable
  have hw := weight_prefix (F := F) (test := test) (b := b) hm
  have hd := ((hw.later n.le_succ).pair ((slopes_fair F).diff_prefix n) (· * ·)).integrable
  have ha' := (stake_prefix (F := F) (test := test) (b := b) (Nat.le_succ_of_le hm)).integrable
  have hl := (live_prefix test n).integrable
  have hl' := (live_prefix test (n+1)).integrable
  have hd' := (hl.sub hl').const_mul A
  have h := avg_le (ha.add hd) (ha'.add hd') (fun x hx => stake_step hb hA (hs x hx))
  rw [avg_add ha hd, (slopes_fair F).cancel n _ hw, add_zero, avg_add ha' hd',
    avg_mul, avg_sub hl hl'] at h
  exact h

/-- Averaging child slopes propagates the final cap backwards. -/
lemma Modulus.earlier (h : Modulus F M A) (hn : n ≤ M) (hx : x ∈ Ioo (0:ℝ) 1) :
    |S F n x| ≤ A := by
  have hall : ∀ i ≤ M, ∀ j < 2^i, |slope F i j| ≤ A := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      intro j hj
      have hl : 0 ≤ pt M j := by unfold pt; positivity
      have hr : pt M (j+1) ≤ 1 := by
        apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^M)).mpr
        rw [one_mul]; exact_mod_cast Nat.succ_le_of_lt hj
      have hw := pt_mono M j
      rw [slope, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^M)]
      exact h _ ⟨hl.trans hw, hr⟩ _ ⟨hl, hw.trans hr⟩
        (by rw [abs_of_nonneg (sub_nonneg.mpr hw), pt_width])
    | of_succ i _ ih =>
      intro j hj
      have h0 := abs_le.mp (ih (2*j) (by rw [pow_succ]; omega))
      have h1 := abs_le.mp (ih (2*j+1) (by rw [pow_succ]; omega))
      exact abs_le.mpr ⟨by linarith [slope_pair F i j], by linarith [slope_pair F i j]⟩
  apply hall n hn
  have hp : (0:ℝ) < 2^n := by positivity
  apply (Nat.floor_lt (mul_pos hp hx.1).le).mpr
  push_cast
  exact mul_lt_of_lt_one_right hp hx.2

private lemma initial (test : ℕ → ℕ → Bool) (F : ℝ → ℝ) (m : ℕ) (hb : 0 ≤ b) :
    avg (fun x => |S F m x| * flag (Live test m x)) ≤ b + avg (stake F test m b m) := by
  have hi := (((S_prefix F m).map abs).pair (live_prefix test m) (· * ·)).integrable
  have ht := (stake_prefix (F := F) (test := test) (b := b) (le_refl m)).integrable
  apply le_trans _ (congrArg (· + avg (stake F test m b m)) (avg_const b)).le
  rw [← avg_add intervalIntegrable_const ht]
  apply avg_le hi (intervalIntegrable_const.add ht)
  intro x _
  by_cases hp : Persists F test m b m x
  · simp [stake, flag, hp, hp.1, direction_self]
  · by_cases hl : Live test m x
    · have hlt : |S F m x| < b := by
        by_contra! h
        apply hp
        refine ⟨hl, fun i h1 h2 => ?_⟩
        rw [le_antisymm h2 h1, direction_self]
        exact h
      simpa [stake, flag, hp, hl] using hlt.le
    · simpa [stake, flag, hp, hl] using hb

private lemma terminal (hm : m ≤ M) (hb : 0 ≤ b) (h : Modulus F M A) :
    avg (stake F test m b M) ≤ A * avg (fun x => flag (Persists F test m b M x)) := by
  rw [← avg_mul]
  apply avg_le (stake_prefix hm).integrable ((persists_prefix hm).integrable.const_mul A)
  intro x hx
  have hd := (direction_le (S F m x) (S F M x)).trans (h.slope_bound hx)
  by_cases hp : Persists F test m b M x
  · simp only [stake, flag, hp, ↓reduceIte, one_mul, mul_one]
    linarith
  · simp [stake, flag, hp]

/-- Section 4 before estimating the persistence probability. The threshold
b is h/2. Charging only the excess over b gives a smaller additive term. -/
theorem surviving_slopes (test : ℕ → ℕ → Bool) (hm : m ≤ M) (hb : 0 ≤ b)
    (h : Modulus F M A) :
    avg (fun x => |S F m x| * flag (Live test m x)) ≤
      b + A * (survival test m - survival test M +
        avg (fun x => flag (Persists F test m b M x))) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans
    (h.slope_bound (x := 1/2) ⟨by norm_num, by norm_num⟩)
  have hi : ∀ i, m ≤ i → i ≤ M →
      avg (stake F test m b m) ≤ avg (stake F test m b i) +
        A * (survival test m - survival test i) := by
    intro i hmi
    induction hmi with
    | refl => intro; simp
    | @step i him ih =>
      intro hi
      have hs := avg_stake_step (test := test) (F := F) him hb hA
        (fun _ hx => h.earlier hi hx)
      linarith only [hs, ih (by omega)]
  linarith only [initial test F m hb, hi M hm le_rfl, terminal (test := test) hm hb h]

#print axioms surviving_slopes

end Packing
