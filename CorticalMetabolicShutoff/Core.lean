module

public import CorticalMetabolicShutoff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CorticalMetabolicShutoff


lemma marginal_nonneg {n k : ℕ} (t : MetabolicTask n k) (π : Policy n k) (a : Fin k) :
    0 ≤ marginal t π a :=
  Finset.sum_nonneg fun s _ => mul_nonneg (t.prior_nonneg s) (π.prob_nonneg s a)

lemma marginal_sum {n k : ℕ} (t : MetabolicTask n k) (π : Policy n k) :
    ∑ a : Fin k, marginal t π a = 1 := by
  unfold marginal
  rw [Finset.sum_comm]
  have h : ∀ s : Fin n, ∑ a : Fin k, t.prior s * π.prob s a = t.prior s := fun s => by
    rw [← Finset.mul_sum, π.prob_sum s, mul_one]
  simp_rw [h]
  exact t.prior_sum

lemma tvInfo_nonneg {n k : ℕ} (t : MetabolicTask n k) (π : Policy n k) : 0 ≤ tvInfo t π := by
  unfold tvInfo
  exact mul_nonneg (by linarith) (Finset.sum_nonneg fun s _ =>
    mul_nonneg (t.prior_nonneg s) (Finset.sum_nonneg fun a _ => abs_nonneg _))

lemma marginal_blind {n k : ℕ} (t : MetabolicTask n k) (q : Fin k → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (a : Fin k) :
    marginal t (blindPolicy q hq0 hq1) a = q a := by
  unfold marginal blindPolicy
  simp only
  rw [← Finset.sum_mul, t.prior_sum, one_mul]

lemma tvInfo_blind {n k : ℕ} (t : MetabolicTask n k) (q : Fin k → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) : tvInfo t (blindPolicy q hq0 hq1) = 0 := by
  unfold tvInfo
  have h0 : ∀ s : Fin n,
      ∑ a : Fin k, |(blindPolicy q hq0 hq1).prob s a - marginal t (blindPolicy q hq0 hq1) a| = 0 := by
    intro s
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [marginal_blind]
    change |q a - q a| = 0
    simp
  simp [h0]

lemma expReward_pointBlind {n k : ℕ} (t : MetabolicTask n k) (a0 : Fin k) :
    expReward t (pointBlindPolicy a0) = blindReward t a0 := by
  unfold expReward pointBlindPolicy blindPolicy blindReward
  simp [ite_mul]

lemma expReward_mixPolicy {n k : ℕ} (t : MetabolicTask n k) (π0 π1 : Policy n k)
    (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    expReward t (mixPolicy g hg0 hg1 π0 π1) =
    (1 - g) * expReward t π0 + g * expReward t π1 := by
  unfold expReward mixPolicy
  simp only
  have hinner : ∀ s : Fin n,
      ∑ a : Fin k, ((1 - g) * π0.prob s a + g * π1.prob s a) * t.U s a =
      (1 - g) * ∑ a : Fin k, π0.prob s a * t.U s a +
      g * ∑ a : Fin k, π1.prob s a * t.U s a := by
    intro s
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [hinner]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

lemma expReward_le_blind_add_tvInfo {n k : ℕ} (t : MetabolicTask n k) (π : Policy n k)
    (u0 : ℝ) (hu0 : ∀ a, blindReward t a ≤ u0) :
    expReward t π ≤ u0 + (t.uMax - t.uMin) * tvInfo t π := by
  let m : ℝ := (t.uMin + t.uMax) / 2
  have hblind_eq :
      ∑ s : Fin n, t.prior s * ∑ a : Fin k, marginal t π a * t.U s a =
      ∑ a : Fin k, marginal t π a * blindReward t a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold blindReward
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hblind_le : ∑ a : Fin k, marginal t π a * blindReward t a ≤ u0 := by
    calc ∑ a : Fin k, marginal t π a * blindReward t a
        ≤ ∑ a : Fin k, marginal t π a * u0 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hu0 a) (marginal_nonneg t π a)
      _ = (∑ a : Fin k, marginal t π a) * u0 := (Finset.sum_mul _ _ _).symm
      _ = u0 := by rw [marginal_sum t π, one_mul]
  have hrow : ∀ s : Fin n,
      ∑ a : Fin k, π.prob s a * t.U s a - ∑ a : Fin k, marginal t π a * t.U s a ≤
      ((t.uMax - t.uMin) / 2) * ∑ a : Fin k, |π.prob s a - marginal t π a| := by
    intro s
    have hzero : ∑ a : Fin k, (π.prob s a - marginal t π a) = 0 := by
      rw [Finset.sum_sub_distrib, π.prob_sum s, marginal_sum t π, sub_self]
    have hshift :
        ∑ a : Fin k, π.prob s a * t.U s a - ∑ a : Fin k, marginal t π a * t.U s a =
        ∑ a : Fin k, (π.prob s a - marginal t π a) * (t.U s a - m) := by
      have h1 : ∑ a : Fin k, (π.prob s a - marginal t π a) * (t.U s a - m) =
          ∑ a : Fin k, (π.prob s a * t.U s a - marginal t π a * t.U s a) -
          ∑ a : Fin k, (π.prob s a - marginal t π a) * m := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]
    rw [hshift, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases t.U_bounds s a with ⟨hUmin, hUmax⟩
    have hm : m = (t.uMin + t.uMax) / 2 := rfl
    have habs : |t.U s a - m| ≤ (t.uMax - t.uMin) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (π.prob s a - marginal t π a) * (t.U s a - m)
        ≤ |(π.prob s a - marginal t π a) * (t.U s a - m)| := le_abs_self _
      _ = |π.prob s a - marginal t π a| * |t.U s a - m| := abs_mul _ _
      _ ≤ |π.prob s a - marginal t π a| * ((t.uMax - t.uMin) / 2) :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = ((t.uMax - t.uMin) / 2) * |π.prob s a - marginal t π a| := mul_comm _ _
  have hdiff : expReward t π - ∑ s : Fin n, t.prior s * ∑ a : Fin k, marginal t π a * t.U s a ≤
      (t.uMax - t.uMin) * tvInfo t π := by
    unfold expReward tvInfo
    rw [← Finset.sum_sub_distrib]
    have hstep :
        ∑ s : Fin n, (t.prior s * ∑ a : Fin k, π.prob s a * t.U s a -
          t.prior s * ∑ a : Fin k, marginal t π a * t.U s a) ≤
        ∑ s : Fin n, t.prior s * (((t.uMax - t.uMin) / 2) * ∑ a : Fin k, |π.prob s a - marginal t π a|) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hrow s) (t.prior_nonneg s)
    have hfactor :
        ∑ s : Fin n, t.prior s * (((t.uMax - t.uMin) / 2) * ∑ a : Fin k, |π.prob s a - marginal t π a|) =
        (t.uMax - t.uMin) * ((1 / 2 : ℝ) * ∑ s : Fin n, t.prior s * ∑ a : Fin k, |π.prob s a - marginal t π a|) := by
      have hcomm :
          ∑ s : Fin n, t.prior s * (((t.uMax - t.uMin) / 2) * ∑ a : Fin k, |π.prob s a - marginal t π a|) =
          ∑ s : Fin n, ((t.uMax - t.uMin) / 2) * (t.prior s * ∑ a : Fin k, |π.prob s a - marginal t π a|) :=
        Finset.sum_congr rfl fun s _ => by ring
      rw [hcomm, ← Finset.mul_sum]
      ring
    linarith
  linarith

lemma mixPolicy_tvInfo {n k : ℕ} (t : MetabolicTask n k) (a0 : Fin k) (π1 : Policy n k)
    (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    tvInfo t (mixPolicy g hg0 hg1 (pointBlindPolicy a0) π1) = g * tvInfo t π1 := by
  have hmarg : ∀ a : Fin k, marginal t (mixPolicy g hg0 hg1 (pointBlindPolicy a0) π1) a =
      (1 - g) * (if a = a0 then (1 : ℝ) else 0) + g * marginal t π1 a := by
    intro a
    unfold marginal mixPolicy pointBlindPolicy blindPolicy
    simp only
    have hsplit :
        ∑ s : Fin n, t.prior s * ((1 - g) * (if a = a0 then (1 : ℝ) else 0) + g * π1.prob s a) =
        ∑ s : Fin n, t.prior s * ((1 - g) * (if a = a0 then (1 : ℝ) else 0)) +
        ∑ s : Fin n, t.prior s * (g * π1.prob s a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hsplit, ← Finset.sum_mul, t.prior_sum, one_mul]
    have h2 : ∑ s : Fin n, t.prior s * (g * π1.prob s a) = g * ∑ s : Fin n, t.prior s * π1.prob s a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [h2]
  unfold tvInfo
  have hrow : ∀ s : Fin n,
      ∑ a : Fin k, |(mixPolicy g hg0 hg1 (pointBlindPolicy a0) π1).prob s a -
        marginal t (mixPolicy g hg0 hg1 (pointBlindPolicy a0) π1) a| =
      g * ∑ a : Fin k, |π1.prob s a - marginal t π1 a| := by
    intro s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmarg a]
    change |((1 - g) * (if a = a0 then (1 : ℝ) else 0) + g * π1.prob s a) -
      ((1 - g) * (if a = a0 then (1 : ℝ) else 0) + g * marginal t π1 a)| =
      g * |π1.prob s a - marginal t π1 a|
    have hsub :
        ((1 - g) * (if a = a0 then (1 : ℝ) else 0) + g * π1.prob s a) -
        ((1 - g) * (if a = a0 then (1 : ℝ) else 0) + g * marginal t π1 a) =
        g * (π1.prob s a - marginal t π1 a) := by ring
    rw [hsub, abs_mul, abs_of_nonneg hg0]
  simp_rw [hrow]
  have houter :
      ∑ s : Fin n, t.prior s * (g * ∑ a : Fin k, |π1.prob s a - marginal t π1 a|) =
      g * ∑ s : Fin n, t.prior s * ∑ a : Fin k, |π1.prob s a - marginal t π1 a| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [houter]
  ring

/-- Global optimality of 0-information shutoff for all metabolic costs `λ ≥ uMax - uMin`. -/
theorem shutoff_global_opt {n k : ℕ} (t : MetabolicTask n k) (a0 : Fin k)
    (hopt : ∀ a, blindReward t a ≤ blindReward t a0) (lam : ℝ) (hlam : t.uMax - t.uMin ≤ lam)
    (π : Policy n k) :
    metabolicObj t lam π ≤ metabolicObj t lam (pointBlindPolicy a0) := by
  have h1 := expReward_le_blind_add_tvInfo t π (blindReward t a0) hopt
  have h2 := tvInfo_nonneg t π
  have h3 : tvInfo t (pointBlindPolicy a0) = 0 := by unfold pointBlindPolicy; exact tvInfo_blind t _ _ _
  have h4 := expReward_pointBlind t a0
  have hmul : (t.uMax - t.uMin) * tvInfo t π ≤ lam * tvInfo t π := mul_le_mul_of_nonneg_right hlam h2
  unfold metabolicObj
  rw [h3, h4, mul_zero]
  linarith

/-- Strict global optimality of 0-information shutoff over any informative policy for `λ > uMax - uMin`. -/
theorem shutoff_strict_opt {n k : ℕ} (t : MetabolicTask n k) (a0 : Fin k)
    (hopt : ∀ a, blindReward t a ≤ blindReward t a0) (lam : ℝ) (hlam : t.uMax - t.uMin < lam)
    (π : Policy n k) (hpos : 0 < tvInfo t π) :
    metabolicObj t lam π < metabolicObj t lam (pointBlindPolicy a0) := by
  have h1 := expReward_le_blind_add_tvInfo t π (blindReward t a0) hopt
  have h3 : tvInfo t (pointBlindPolicy a0) = 0 := by unfold pointBlindPolicy; exact tvInfo_blind t _ _ _
  have h4 := expReward_pointBlind t a0
  have hmul : (t.uMax - t.uMin) * tvInfo t π < lam * tvInfo t π := mul_lt_mul_of_pos_right hlam hpos
  unfold metabolicObj
  rw [h3, h4, mul_zero]
  linarith

lemma taskWitness_blindReward (a : Fin 2) : blindReward taskWitness a = (1 / 2 : ℝ) := by
  unfold blindReward taskWitness
  simp only
  rw [← Finset.mul_sum]
  simp

lemma taskWitness_marginal_id (a : Fin 2) : marginal taskWitness idPolicy a = (1 / 2 : ℝ) := by
  unfold marginal taskWitness idPolicy
  simp only
  rw [← Finset.mul_sum]
  simp

lemma taskWitness_expReward_id : expReward taskWitness idPolicy = 1 := by
  unfold expReward taskWitness idPolicy
  simp only
  have h1 : ∀ s : Fin 2, ∑ a : Fin 2, (if s = a then (1 : ℝ) else 0) * (if s = a then (1 : ℝ) else 0) = 1 := by
    intro s
    have h2 : ∀ a : Fin 2, (if s = a then (1 : ℝ) else 0) * (if s = a then (1 : ℝ) else 0) =
        if s = a then (1 : ℝ) else 0 := fun a => by by_cases h : s = a <;> simp [h]
    simp_rw [h2]
    simp
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Nat.cast_ofNat]
  linarith

lemma taskWitness_tvInfo_id : tvInfo taskWitness idPolicy = (1 / 2 : ℝ) := by
  unfold tvInfo
  simp_rw [taskWitness_marginal_id]
  unfold taskWitness idPolicy
  simp only
  have h1 : ∀ s : Fin 2, ∑ a : Fin 2, |(if s = a then (1 : ℝ) else 0) - (1 / 2 : ℝ)| = 1 := by
    intro s
    have h2 : ∀ a : Fin 2, |(if s = a then (1 : ℝ) else 0) - (1 / 2 : ℝ)| = (1 / 2 : ℝ) := by
      intro a
      by_cases h : s = a
      · rw [ite_eq_left h, abs_of_nonneg (by linarith)]
        linarith
      · rw [ite_eq_right h, abs_of_neg (by linarith)]
        linarith
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Nat.cast_ofNat]
    linarith
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Nat.cast_ofNat]
  linarith

/-- Sharpness witness: on `taskWitness`, optimal gain jumps discontinuously from `g* = 1` (`λ < 1`) to `g* = 0` (`λ > 1`). -/
theorem first_order_shutoff_sharp_witness (lam g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    metabolicObj taskWitness lam (mixPolicy g hg0 hg1 (pointBlindPolicy (0 : Fin 2)) idPolicy) =
      (1 / 2 : ℝ) + g * (1 - lam) / 2 ∧
    (lam < 1 → g < 1 →
      metabolicObj taskWitness lam (mixPolicy g hg0 hg1 (pointBlindPolicy (0 : Fin 2)) idPolicy) <
      metabolicObj taskWitness lam idPolicy) ∧
    (1 < lam → 0 < g →
      metabolicObj taskWitness lam (mixPolicy g hg0 hg1 (pointBlindPolicy (0 : Fin 2)) idPolicy) <
      metabolicObj taskWitness lam (pointBlindPolicy (0 : Fin 2))) := by
  have hobj : metabolicObj taskWitness lam (mixPolicy g hg0 hg1 (pointBlindPolicy (0 : Fin 2)) idPolicy) =
      (1 / 2 : ℝ) + g * (1 - lam) / 2 := by
    unfold metabolicObj
    rw [expReward_mixPolicy, mixPolicy_tvInfo, expReward_pointBlind,
      taskWitness_blindReward, taskWitness_expReward_id, taskWitness_tvInfo_id]
    ring
  have hid : metabolicObj taskWitness lam idPolicy = 1 - lam / 2 := by
    unfold metabolicObj
    rw [taskWitness_expReward_id, taskWitness_tvInfo_id]
    ring
  have hbl : metabolicObj taskWitness lam (pointBlindPolicy (0 : Fin 2)) = 1 / 2 := by
    unfold metabolicObj
    have htv0 : tvInfo taskWitness (pointBlindPolicy (0 : Fin 2)) = 0 := by
      unfold pointBlindPolicy; exact tvInfo_blind taskWitness _ _ _
    rw [expReward_pointBlind, taskWitness_blindReward, htv0]
    ring
  refine ⟨hobj, ?_, ?_⟩
  · intro hlam hg
    rw [hobj, hid]
    have hpos : 0 < (1 - g) * (1 - lam) := mul_pos (by linarith) (by linarith)
    have hdiff : (1 - lam / 2) - ((1 / 2 : ℝ) + g * (1 - lam) / 2) = (1 - g) * (1 - lam) / 2 := by ring
    linarith
  · intro hlam hg
    rw [hobj, hbl]
    have hpos : 0 < g * (lam - 1) := mul_pos hg (by linarith)
    have hdiff : (1 / 2 : ℝ) - ((1 / 2 : ℝ) + g * (1 - lam) / 2) = g * (lam - 1) / 2 := by ring
    linarith



lemma kalmanPrecision_ratCast (lam sigma2 : ℚ) :
    ((1 / (sigma2 + lam) : ℚ) : ℝ) = kalmanPrecision (lam : ℝ) (sigma2 : ℝ) := by
  unfold kalmanPrecision
  simp

theorem kalman_precision_pos (lam sigma2 : ℝ) (hlam : 0 < lam) (hsig : 0 < sigma2) :
    0 < kalmanPrecision lam sigma2 := by
  unfold kalmanPrecision
  positivity

/-- Unique global optimality of strictly positive Kalman precision for all finite `λ, σ² > 0`. -/
theorem kalman_precision_unique_opt (lam sigma2 c pi : ℝ) (hlam : 0 < lam) (hsig : 0 < sigma2) :
    kalmanLoss lam sigma2 c (kalmanPrecision lam sigma2) ≤ kalmanLoss lam sigma2 c pi ∧
    (pi ≠ kalmanPrecision lam sigma2 →
      kalmanLoss lam sigma2 c (kalmanPrecision lam sigma2) < kalmanLoss lam sigma2 c pi) := by
  have hpos : 0 < sigma2 + lam := by linarith
  have hne : sigma2 + lam ≠ 0 := ne_of_gt hpos
  have h1 : (sigma2 + lam) * (1 / (sigma2 + lam)) = 1 := by rw [one_div]; exact mul_inv_cancel₀ hne
  have hdiff : kalmanLoss lam sigma2 c pi - kalmanLoss lam sigma2 c (kalmanPrecision lam sigma2) =
      (sigma2 + lam) * (pi - kalmanPrecision lam sigma2) ^ 2 := by
    unfold kalmanLoss kalmanPrecision
    have h2 : (sigma2 + lam) * (pi - 1 / (sigma2 + lam)) ^ 2 = (sigma2 + lam) * pi ^ 2 -
        2 * ((sigma2 + lam) * (1 / (sigma2 + lam))) * pi +
        ((sigma2 + lam) * (1 / (sigma2 + lam))) * (1 / (sigma2 + lam)) := by ring
    have h3 : (sigma2 + lam) * (1 / (sigma2 + lam)) ^ 2 =
        ((sigma2 + lam) * (1 / (sigma2 + lam))) * (1 / (sigma2 + lam)) := by ring
    rw [h2, h3, h1]
    ring
  constructor
  · have hsq : 0 ≤ (sigma2 + lam) * (pi - kalmanPrecision lam sigma2) ^ 2 := by positivity
    linarith
  · intro hpi
    have hsq : 0 < (sigma2 + lam) * (pi - kalmanPrecision lam sigma2) ^ 2 :=
      mul_pos hpos (sq_pos_of_ne_zero (sub_ne_zero.mpr hpi))
    linarith

theorem kalman_beats_shutoff (lam sigma2 c : ℝ) (hlam : 0 < lam) (hsig : 0 < sigma2) :
    kalmanLoss lam sigma2 c (kalmanPrecision lam sigma2) < kalmanLoss lam sigma2 c 0 :=
  (kalman_precision_unique_opt lam sigma2 c 0 hlam hsig).2
    (ne_of_lt (kalman_precision_pos lam sigma2 hlam hsig))



lemma buildRunTree_depth {N A : ℕ} (L : ℕ) (hA : 0 < A) (d off : ℕ) :
    (buildRunTree (N := N) L hA d off).depth = d := by
  induction d generalizing off with
  | zero => rfl
  | succ d ih => simp only [buildRunTree, QueryTree.depth, ih, max_self]; omega

lemma buildRunTree_size {N A : ℕ} (L : ℕ) (hA : 0 < A) (d off : ℕ) :
    (buildRunTree (N := N) L hA d off).size = 2 ^ d - 1 := by
  induction d generalizing off with
  | zero => rfl
  | succ d ih =>
    simp only [buildRunTree, QueryTree.size, ih, Nat.pow_succ]
    have h1 : 0 < 2 ^ d := by positivity
    omega

lemma size_add_one_le_two_pow_depth {N A : ℕ} (T : QueryTree N A) : T.size + 1 ≤ 2 ^ T.depth := by
  induction T with
  | leaf a => simp [QueryTree.size, QueryTree.depth]
  | split t lo hi ihlo ihhi =>
    simp only [QueryTree.size, QueryTree.depth]
    have h1 : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h3 : 2 ^ (1 + max lo.depth hi.depth) = 2 * 2 ^ max lo.depth hi.depth := by rw [add_comm, Nat.pow_succ]; omega
    omega

lemma nat_div_eq_of_bounds {x q L : ℕ} (hL : 0 < L) (hlo : q * L ≤ x) (hhi : x < (q + 1) * L) :
    x / L = q := by
  have hdm : L * (x / L) + x % L = x := Nat.div_add_mod x L
  have hmlt : x % L < L := Nat.mod_lt x hL
  by_cases h1 : x / L < q
  · have hm1 : (x / L + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
    have heq1 : (x / L + 1) * L = L * (x / L) + L := by ring
    omega
  · by_cases h2 : q < x / L
    · have hm2 : (q + 1) * L ≤ (x / L) * L := Nat.mul_le_mul_right L (by omega)
      have heq2 : (x / L) * L = L * (x / L) := by ring
      omega
    · omega

lemma transitions_le_size {N A : ℕ} (T : QueryTree N A) : transitions T.eval ≤ T.size := by
  induction T with
  | leaf a =>
    unfold transitions QueryTree.size
    simp [QueryTree.eval]
  | split t lo hi ihlo ihhi =>
    let S (f : Fin N → Fin A) : Finset (Fin (N - 1)) :=
      Finset.univ.filter (fun i : Fin (N - 1) =>
        f ⟨i.val, by have := i.isLt; omega⟩ ≠ f ⟨i.val + 1, by have := i.isLt; omega⟩)
    let S_T := S (QueryTree.split t lo hi).eval
    let S_lo := S lo.eval
    let S_hi := S hi.eval
    have hST : transitions (QueryTree.split t lo hi).eval = S_T.card := rfl
    have hSlo : S_lo.card ≤ lo.size := ihlo
    have hShi : S_hi.card ≤ hi.size := ihhi
    have hsz : (QueryTree.split t lo hi).size = 1 + lo.size + hi.size := rfl
    rw [hST, hsz]
    by_cases ht : 0 < t ∧ t < N
    · have hsub : S_T ⊆ insert ⟨t - 1, by omega⟩ (S_lo ∪ S_hi) := by
        intro i hiT
        have hne : (QueryTree.split t lo hi).eval ⟨i.val, by have := i.isLt; omega⟩ ≠
            (QueryTree.split t lo hi).eval ⟨i.val + 1, by have := i.isLt; omega⟩ :=
          (Finset.mem_filter.mp hiT).2
        dsimp only [QueryTree.eval] at hne
        by_cases h1 : i.val + 1 < t
        · have h0 : i.val < t := by omega
          rw [ite_eq_left h0, ite_eq_left h1] at hne
          exact Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
        · by_cases h0 : i.val < t
          · have heq : i = ⟨t - 1, by omega⟩ := Fin.ext (show i.val = t - 1 by omega)
            rw [heq]
            exact Finset.mem_insert_self _ _
          · rw [ite_eq_right h0, ite_eq_right h1] at hne
            exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      have hcard : S_T.card ≤ (insert ⟨t - 1, by omega⟩ (S_lo ∪ S_hi)).card := Finset.card_le_card hsub
      have hins : (insert ⟨t - 1, by omega⟩ (S_lo ∪ S_hi)).card ≤ (S_lo ∪ S_hi).card + 1 := Finset.card_insert_le _ _
      have hunion : (S_lo ∪ S_hi).card ≤ S_lo.card + S_hi.card := Finset.card_union_le _ _
      omega
    · have hsub : S_T ⊆ S_lo ∪ S_hi := by
        intro i hiT
        have hne : (QueryTree.split t lo hi).eval ⟨i.val, by have := i.isLt; omega⟩ ≠
            (QueryTree.split t lo hi).eval ⟨i.val + 1, by have := i.isLt; omega⟩ :=
          (Finset.mem_filter.mp hiT).2
        dsimp only [QueryTree.eval] at hne
        by_cases h1 : i.val + 1 < t
        · have h0 : i.val < t := by omega
          rw [ite_eq_left h0, ite_eq_left h1] at hne
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        · have h0 : ¬ (i.val < t) := by have := i.isLt; omega
          rw [ite_eq_right h0, ite_eq_right h1] at hne
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hcard : S_T.card ≤ (S_lo ∪ S_hi).card := Finset.card_le_card hsub
      have hunion : (S_lo ∪ S_hi).card ≤ S_lo.card + S_hi.card := Finset.card_union_le _ _
      omega

lemma safeLow_attained (m : ℕ) :
    ∃ T : QueryTree (2 ^ m) 2, ValidTree (safeLow m) T := by
  have aux : ∀ d : ℕ, ∃ T : QueryTree (2 ^ m) 2,
      ∀ i : Fin (2 ^ m), i.val < d → safeLow m i (T.eval i) := by
    intro d
    induction d with
    | zero =>
      refine ⟨.leaf 0, ?_⟩
      intro i hi
      omega
    | succ d ih =>
      obtain ⟨T, hT⟩ := ih
      let a : Fin 2 := ⟨d % 2, Nat.mod_lt _ (by decide)⟩
      refine ⟨.split d T (.leaf a), ?_⟩
      intro i hi
      by_cases h : i.val < d
      · rw [QueryTree.eval, ite_eq_left h]
        exact hT i h
      · rw [QueryTree.eval, ite_eq_right h, QueryTree.eval]
        change d % 2 = i.val % 2
        exact congrArg (fun x : ℕ => x % 2) (show d = i.val by omega)
  obtain ⟨T, hT⟩ := aux (2 ^ m)
  exact ⟨T, fun i => hT i i.isLt⟩

lemma safeLow_query_lower_bound (m : ℕ) (T : QueryTree (2 ^ m) 2) (hT : ValidTree (safeLow m) T) :
    2 ^ m - 1 ≤ T.size ∧ m ≤ T.depth := by
  have htr : transitions T.eval = 2 ^ m - 1 := by
    unfold transitions
    have hfilt : Finset.univ.filter (fun i : Fin (2 ^ m - 1) =>
        T.eval ⟨i.val, by have := i.isLt; omega⟩ ≠
        T.eval ⟨i.val + 1, by have := i.isLt; omega⟩) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro heq
      have h1 : (T.eval ⟨i.val, by have := i.isLt; omega⟩).val = i.val % 2 := hT _
      have h2 : (T.eval ⟨i.val + 1, by have := i.isLt; omega⟩).val = (i.val + 1) % 2 := hT _
      have hval := congrArg Fin.val heq
      omega
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hsize : 2 ^ m - 1 ≤ T.size := by
    have hle := transitions_le_size T
    omega
  have hdepth : m ≤ T.depth := by
    have hpos : 0 < 2 ^ m := by positivity
    have hszd := size_add_one_le_two_pow_depth T
    by_contra hlt
    have h1 : T.depth + 1 ≤ m := by omega
    have h2 : 2 ^ (T.depth + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h1
    have h3 : 2 ^ (T.depth + 1) = 2 * 2 ^ T.depth := by rw [Nat.pow_succ]; omega
    have h4 : 0 < 2 ^ T.depth := by positivity
    omega
  exact ⟨hsize, hdepth⟩

lemma buildRunTree_eval {N A : ℕ} (L : ℕ) (hL : 0 < L) (hA : 0 < A) (d off : ℕ)
    (i : Fin N) (hlo : off * L ≤ i.val) (hhi : i.val < (off + 2 ^ d) * L)
    (hbound : off + 2 ^ d ≤ A) :
    ((buildRunTree (N := N) L hA d off).eval i).val = i.val / L := by
  induction d generalizing off with
  | zero =>
    simp only [buildRunTree, QueryTree.eval, Nat.pow_zero] at *
    rw [Nat.mod_eq_of_lt (by omega)]
    exact (nat_div_eq_of_bounds hL hlo hhi).symm
  | succ d ih =>
    dsimp only [buildRunTree, QueryTree.eval]
    by_cases hlt : i.val < (off + 2 ^ d) * L
    · rw [ite_eq_left hlt]
      exact ih off hlo hlt (by rw [Nat.pow_succ] at hbound; omega)
    · rw [ite_eq_right hlt]
      have hhi' : i.val < (off + 2 ^ d + 2 ^ d) * L := by
        have heq : off + 2 ^ d + 2 ^ d = off + 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        rw [heq]
        exact hhi
      exact ih (off + 2 ^ d) (by omega) hhi' (by rw [Nat.pow_succ] at hbound; omega)

lemma runMergeTree_valid (r m s : ℕ) (hrm : r ≤ m) (hs : 0 < s) :
    ValidTree (safeHigh r m s) (runMergeTree r m s) := by
  intro i
  unfold safeHigh runMergeTree
  have hL : 0 < runLen r m s := by unfold runLen; positivity
  have hprod : 2 ^ r * runLen r m s = s * 2 ^ m := by
    unfold runLen
    calc 2 ^ r * (s * 2 ^ (m - r)) = s * (2 ^ r * 2 ^ (m - r)) := by ring
      _ = s * 2 ^ (r + (m - r)) := by rw [← Nat.pow_add]
      _ = s * 2 ^ m := by rw [show r + (m - r) = m by omega]
  have hhi : i.val < (0 + 2 ^ r) * runLen r m s := by
    rw [zero_add, hprod]
    exact i.isLt
  exact buildRunTree_eval (runLen r m s) hL (by positivity) r 0 i (by simp) hhi (by omega)

lemma safeLow_entropy (m : ℕ) (hm : 1 ≤ m) (T : QueryTree (2 ^ m) 2) (hT : ValidTree (safeLow m) T) :
    shannonEntropy (empProb T.eval) = Real.log 2 := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [Nat.pow_succ]
    ring
  have hcard : ∀ a : Fin 2,
      (Finset.univ.filter (fun s : Fin (2 ^ m) => T.eval s = a)).card = 2 ^ (m - 1) := by
    intro a
    let g : Fin (2 ^ (m - 1)) → Fin (2 ^ m) :=
      fun j => ⟨2 * j.val + a.val, by have := j.isLt; have := a.isLt; omega⟩
    have hinj : Function.Injective g := by
      intro j1 j2 h
      have hv := congrArg Fin.val h
      dsimp only [g] at hv
      exact Fin.ext (by omega)
    have himg : Finset.univ.image g = Finset.univ.filter (fun s : Fin (2 ^ m) => T.eval s = a) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        apply Fin.ext
        have h1 := hT (g j)
        unfold safeLow at h1
        rw [h1]
        change (2 * j.val + a.val) % 2 = a.val
        have := a.isLt
        omega
      · intro hs
        have h1 := hT s
        unfold safeLow at h1
        rw [hs] at h1
        refine ⟨⟨s.val / 2, by have := s.isLt; omega⟩, Fin.ext ?_⟩
        dsimp only [g]
        omega
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hprob : ∀ a : Fin 2, empProb T.eval a = (1 / 2 : ℝ) := by
    intro a
    unfold empProb
    rw [hcard a]
    have hpowR : ((2 ^ m : ℕ) : ℝ) = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
    have hpowPos : 0 < 2 ^ m := by positivity
    have hpos2 : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr hpowPos
    rw [div_eq_iff (ne_of_gt hpos2), hpowR]
    ring
  unfold shannonEntropy
  simp_rw [hprob]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Nat.cast_ofNat]
  have hlog : Real.log (1 / 2 : ℝ) = - Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hlog]
  linarith

lemma safeHigh_entropy (r m s : ℕ) (hrm : r ≤ m) (hs : 0 < s)
    (T : QueryTree (s * 2 ^ m) (2 ^ r)) (hT : ValidTree (safeHigh r m s) T) :
    shannonEntropy (empProb T.eval) = (r : ℝ) * Real.log 2 := by
  have hL : 0 < runLen r m s := by unfold runLen; positivity
  have hN : s * 2 ^ m = 2 ^ r * runLen r m s := by
    unfold runLen
    calc s * 2 ^ m = s * 2 ^ (r + (m - r)) := by rw [show r + (m - r) = m by omega]
      _ = s * (2 ^ r * 2 ^ (m - r)) := by rw [Nat.pow_add]
      _ = 2 ^ r * (s * 2 ^ (m - r)) := by ring
  have hcard : ∀ a : Fin (2 ^ r),
      (Finset.univ.filter (fun i : Fin (s * 2 ^ m) => T.eval i = a)).card = runLen r m s := by
    intro a
    let L := runLen r m s
    have hNL : s * 2 ^ m = 2 ^ r * L := hN
    let g : Fin L → Fin (s * 2 ^ m) := fun j =>
      ⟨a.val * L + j.val, by
        have ha : a.val + 1 ≤ 2 ^ r := a.isLt
        have hm : (a.val + 1) * L ≤ 2 ^ r * L := Nat.mul_le_mul_right L ha
        have hexp : (a.val + 1) * L = a.val * L + L := by ring
        have hj := j.isLt
        omega⟩
    have hinj : Function.Injective g := by
      intro j1 j2 h
      have hv := congrArg Fin.val h
      dsimp only [g] at hv
      exact Fin.ext (by omega)
    have himg : Finset.univ.image g = Finset.univ.filter (fun i : Fin (s * 2 ^ m) => T.eval i = a) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        apply Fin.ext
        have h1 : (T.eval (g j)).val = (a.val * L + j.val) / L := hT (g j)
        rw [h1]
        have hexp : (a.val + 1) * L = a.val * L + L := by ring
        have hj := j.isLt
        exact nat_div_eq_of_bounds (L := L) (q := a.val)
          (x := a.val * L + j.val) hL (by omega) (by omega)
      · intro hi
        have h1 : (T.eval i).val = i.val / L := hT i
        rw [hi] at h1
        refine ⟨⟨i.val % L, Nat.mod_lt i.val hL⟩, Fin.ext ?_⟩
        dsimp only [g]
        have hdm : L * (i.val / L) + i.val % L = i.val := Nat.div_add_mod i.val L
        have hcomm : (i.val / L) * L = L * (i.val / L) := by ring
        rw [h1]
        omega
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hrPos : 0 < 2 ^ r := by positivity
  have hposR : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr hrPos
  have hinv : ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hposR)
  have hprob : ∀ a : Fin (2 ^ r), empProb T.eval a = 1 / ((2 ^ r : ℕ) : ℝ) := by
    intro a
    unfold empProb
    rw [hcard a]
    have hNR : ((s * 2 ^ m : ℕ) : ℝ) = ((2 ^ r : ℕ) : ℝ) * ((runLen r m s : ℕ) : ℝ) := by
      rw [hN, Nat.cast_mul]
    have hNpos : 0 < s * 2 ^ m := by positivity
    have hposN : (0 : ℝ) < ((s * 2 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_eq_iff (ne_of_gt hposN), hNR, one_div]
    calc ((runLen r m s : ℕ) : ℝ)
        = 1 * ((runLen r m s : ℕ) : ℝ) := (one_mul _).symm
      _ = (((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ)⁻¹) * ((runLen r m s : ℕ) : ℝ) := by rw [hinv]
      _ = ((2 ^ r : ℕ) : ℝ)⁻¹ * (((2 ^ r : ℕ) : ℝ) * ((runLen r m s : ℕ) : ℝ)) := by ring
  unfold shannonEntropy
  simp_rw [hprob]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlog : Real.log (1 / ((2 ^ r : ℕ) : ℝ)) = -((r : ℝ) * Real.log 2) := by
    rw [one_div, Real.log_inv, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog, one_div]
  calc -(((2 ^ r : ℕ) : ℝ) * (((2 ^ r : ℕ) : ℝ)⁻¹ * -((r : ℝ) * Real.log 2)))
      = (((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ)⁻¹) * ((r : ℝ) * Real.log 2) := by ring
    _ = 1 * ((r : ℝ) * Real.log 2) := by rw [hinv]
    _ = (r : ℝ) * Real.log 2 := one_mul _

/-- Arbitrary-run Anti-Shannon Inversion: strictly larger state cardinality and higher action entropy yield strictly smaller optimal query depth and size via contiguous safe-action run merging. -/
theorem anti_shannon_arbitrary_run_inversion (r m s : ℕ) (hr : 2 ≤ r) (hrm : r < m) (hs : 2 ≤ s) :
    2 ^ m < s * 2 ^ m ∧ ∃ T_high : QueryTree (s * 2 ^ m) (2 ^ r), ValidTree (safeHigh r m s) T_high ∧
      ∀ T_low : QueryTree (2 ^ m) 2, ValidTree (safeLow m) T_low →
        shannonEntropy (empProb T_low.eval) < shannonEntropy (empProb T_high.eval) ∧
        T_high.depth < T_low.depth ∧ T_high.size < T_low.size := by
  have hpow : 0 < 2 ^ m := by positivity
  have hmul : 2 * 2 ^ m ≤ s * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hs
  refine ⟨by omega, runMergeTree r m s, runMergeTree_valid r m s (by omega) (by omega), ?_⟩
  intro T_low hlow
  rcases safeLow_query_lower_bound m T_low hlow with ⟨hlbs, hlbd⟩
  have hEl := safeLow_entropy m (by omega) T_low hlow
  have hEh := safeHigh_entropy r m s (by omega) (by omega) (runMergeTree r m s)
    (runMergeTree_valid r m s (by omega) (by omega))
  have hlog : 0 < Real.log 2 := Real.log_pos (by linarith)
  have hrR : (1 : ℝ) < (r : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hEnt : shannonEntropy (empProb T_low.eval) < shannonEntropy (empProb (runMergeTree r m s).eval) := by
    rw [hEl, hEh]
    have hmulLog : (1 : ℝ) * Real.log 2 < (r : ℝ) * Real.log 2 := mul_lt_mul_of_pos_right hrR hlog
    linarith
  have hhd : (runMergeTree r m s).depth = r := buildRunTree_depth _ _ _ _
  have hhs : (runMergeTree r m s).size = 2 ^ r - 1 := buildRunTree_size _ _ _ _
  have hpr : 2 ^ (r + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
  have hpr0 : 0 < 2 ^ r := by positivity
  exact ⟨hEnt, by omega, by omega⟩

/-- Unified First-Order Metabolic Shutoff vs Smooth Bayesian Kalman Precision & Arbitrary-Run Anti-Shannon Inversion Theorem. -/
theorem cortical_metabolic_shutoff_main :
    (∀ {n k : ℕ} (t : MetabolicTask n k) (a0 : Fin k),
      (∀ a, blindReward t a ≤ blindReward t a0) →
      ∀ lam : ℝ, t.uMax - t.uMin ≤ lam → ∀ π : Policy n k,
        metabolicObj t lam π ≤ metabolicObj t lam (pointBlindPolicy a0)) ∧
    (∀ lam sigma2 c pi : ℝ, 0 < lam → 0 < sigma2 →
      0 < kalmanPrecision lam sigma2 ∧
      kalmanLoss lam sigma2 c (kalmanPrecision lam sigma2) ≤ kalmanLoss lam sigma2 c pi ∧
      kalmanLoss lam sigma2 c (kalmanPrecision lam sigma2) < kalmanLoss lam sigma2 c 0) ∧
    (∀ r m s : ℕ, 2 ≤ r → r < m → 2 ≤ s →
      2 ^ m < s * 2 ^ m ∧ ∃ T_high : QueryTree (s * 2 ^ m) (2 ^ r), ValidTree (safeHigh r m s) T_high ∧
        ∀ T_low : QueryTree (2 ^ m) 2, ValidTree (safeLow m) T_low →
          shannonEntropy (empProb T_low.eval) < shannonEntropy (empProb T_high.eval) ∧
          T_high.depth < T_low.depth ∧ T_high.size < T_low.size) :=
  ⟨fun t a0 hopt lam hlam π => shutoff_global_opt t a0 hopt lam hlam π,
   fun lam sigma2 c pi hlam hsig =>
     ⟨kalman_precision_pos lam sigma2 hlam hsig,
      (kalman_precision_unique_opt lam sigma2 c pi hlam hsig).1,
      kalman_beats_shutoff lam sigma2 c hlam hsig⟩,
   fun r m s hr hrm hs => anti_shannon_arbitrary_run_inversion r m s hr hrm hs⟩


end CorticalMetabolicShutoff
