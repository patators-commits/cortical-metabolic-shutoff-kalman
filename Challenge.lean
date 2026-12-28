module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CorticalMetabolicShutoff

/-- Finite-state, finite-action decision task with bounded utilities `[uMin, uMax]`. -/
structure MetabolicTask (n k : ℕ) where
  hn : 0 < n
  hk : 0 < k
  prior : Fin n → ℝ
  prior_nonneg : ∀ s, 0 ≤ prior s
  prior_sum : ∑ s, prior s = 1
  U : Fin n → Fin k → ℝ
  uMin : ℝ
  uMax : ℝ
  U_bounds : ∀ s a, uMin ≤ U s a ∧ U s a ≤ uMax

/-- Stochastic state-conditioned action policy `π(a | s)`. -/
structure Policy (n k : ℕ) where
  prob : Fin n → Fin k → ℝ
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  prob_sum : ∀ s, ∑ a, prob s a = 1

def expReward {n k : ℕ} (t : MetabolicTask n k) (π : Policy n k) : ℝ :=
  ∑ s : Fin n, t.prior s * ∑ a : Fin k, π.prob s a * t.U s a

def marginal {n k : ℕ} (t : MetabolicTask n k) (π : Policy n k) (a : Fin k) : ℝ :=
  ∑ s : Fin n, t.prior s * π.prob s a

/-- Total-variation state-action information cost `I_TV(S; A)` under policy `π`. -/
noncomputable def tvInfo {n k : ℕ} (t : MetabolicTask n k) (π : Policy n k) : ℝ :=
  (1 / 2 : ℝ) * ∑ s : Fin n, t.prior s * ∑ a : Fin k, |π.prob s a - marginal t π a|

/-- Metabolic cognition objective `E[U(S, A)] - λ · I_TV(S; A)`. -/
noncomputable def metabolicObj {n k : ℕ} (t : MetabolicTask n k) (lam : ℝ) (π : Policy n k) : ℝ :=
  expReward t π - lam * tvInfo t π

def blindPolicy {n k : ℕ} (q : Fin k → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) : Policy n k :=
  ⟨fun _ a => q a, fun _ a => hq0 a, fun _ => hq1⟩

def blindReward {n k : ℕ} (t : MetabolicTask n k) (a : Fin k) : ℝ :=
  ∑ s : Fin n, t.prior s * t.U s a

def pointBlindPolicy {n k : ℕ} (a0 : Fin k) : Policy n k :=
  blindPolicy (fun a => if a = a0 then 1 else 0)
    (fun _ => ite_nonneg zero_le_one le_rfl)
    ((Finset.sum_ite_eq' Finset.univ a0 (fun _ => (1 : ℝ))).trans (ite_eq_left (Finset.mem_univ a0)))

def mixPolicy {n k : ℕ} (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (π0 π1 : Policy n k) : Policy n k where
  prob := fun s a => (1 - g) * π0.prob s a + g * π1.prob s a
  prob_nonneg := fun s a =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr hg1) (π0.prob_nonneg s a)) (mul_nonneg hg0 (π1.prob_nonneg s a))
  prob_sum := fun s =>
    Finset.sum_add_distrib.trans
      ((congrArg₂ (· + ·)
        ((Finset.mul_sum Finset.univ (fun a => π0.prob s a) (1 - g)).symm.trans
          ((congrArg ((1 - g) * ·) (π0.prob_sum s)).trans (mul_one (1 - g))))
        ((Finset.mul_sum Finset.univ (fun a => π1.prob s a) g).symm.trans
          ((congrArg (g * ·) (π1.prob_sum s)).trans (mul_one g)))).trans
        (sub_add_cancel 1 g))

/-- Constructive 2-state, 2-action witness task attaining the sharp threshold `λ*_max = 1`. -/
noncomputable def taskWitness : MetabolicTask 2 2 where
  hn := Nat.zero_lt_succ 1
  hk := Nat.zero_lt_succ 1
  prior := fun _ => (1 / 2 : ℝ)
  prior_nonneg := fun _ => div_nonneg zero_le_one zero_le_two
  prior_sum := (Fin.sum_univ_two (fun _ : Fin 2 => (1 / 2 : ℝ))).trans (add_halves (1 : ℝ))
  U := fun s a => if s = a then (1 : ℝ) else 0
  uMin := 0
  uMax := 1
  U_bounds := fun s a =>
    if h : s = a then
      ⟨(ite_eq_left h).symm ▸ zero_le_one, (ite_eq_left h).symm ▸ le_rfl⟩
    else
      ⟨(ite_eq_right h).symm ▸ le_rfl, (ite_eq_right h).symm ▸ zero_le_one⟩

def idPolicy : Policy 2 2 where
  prob := fun s a => if s = a then 1 else 0
  prob_nonneg := fun _ _ => ite_nonneg zero_le_one le_rfl
  prob_sum := fun s =>
    (Finset.sum_ite_eq Finset.univ s (fun _ => (1 : ℝ))).trans (ite_eq_left (Finset.mem_univ s))

/-- Smooth Bayesian Kalman precision weight `π*(λ, σ²) = 1 / (σ² + λ)`. -/
noncomputable def kalmanPrecision (lam sigma2 : ℝ) : ℝ := 1 / (sigma2 + lam)

/-- Quadratic predictive-coding free-energy loss minimized by `kalmanPrecision`. -/
def kalmanLoss (lam sigma2 c pi : ℝ) : ℝ := (sigma2 + lam) * pi ^ 2 - 2 * pi + c

/-- Threshold comparison query tree mapping sensory lattice states `Fin N` to actions `Fin A`. -/
inductive QueryTree (N A : ℕ) : Type where
  | leaf (a : Fin A) : QueryTree N A
  | split (t : ℕ) (lo hi : QueryTree N A) : QueryTree N A

def QueryTree.eval {N A : ℕ} : QueryTree N A → Fin N → Fin A
  | .leaf a, _ => a
  | .split t lo hi, s => if s.val < t then lo.eval s else hi.eval s

def QueryTree.depth {N A : ℕ} : QueryTree N A → ℕ
  | .leaf _ => 0
  | .split _ lo hi => 1 + max lo.depth hi.depth

def QueryTree.size {N A : ℕ} : QueryTree N A → ℕ
  | .leaf _ => 0
  | .split _ lo hi => 1 + lo.size + hi.size

def ValidTree {N A : ℕ} (safe : Fin N → Fin A → Prop) (T : QueryTree N A) : Prop :=
  ∀ s : Fin N, safe s (T.eval s)

def transitions {N A : ℕ} (f : Fin N → Fin A) : ℕ :=
  (Finset.univ.filter (fun i : Fin (N - 1) =>
    f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ ≠
    f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)).card

noncomputable def empProb {N A : ℕ} (f : Fin N → Fin A) (a : Fin A) : ℝ :=
  ((Finset.univ.filter (fun s : Fin N => f s = a)).card : ℝ) / (N : ℝ)

noncomputable def shannonEntropy {A : ℕ} (p : Fin A → ℝ) : ℝ :=
  - ∑ a : Fin A, p a * Real.log (p a)

def safeLow (m : ℕ) (i : Fin (2 ^ m)) (a : Fin 2) : Prop := a.val = i.val % 2

def runLen (r m s : ℕ) : ℕ := s * 2 ^ (m - r)

def safeHigh (r m s : ℕ) (i : Fin (s * 2 ^ m)) (a : Fin (2 ^ r)) : Prop :=
  a.val = i.val / runLen r m s

def buildRunTree {N A : ℕ} (L : ℕ) (hA : 0 < A) : (d : ℕ) → (off : ℕ) → QueryTree N A
  | 0, off => .leaf ⟨off % A, Nat.mod_lt _ hA⟩
  | d + 1, off => .split ((off + 2 ^ d) * L)
      (buildRunTree L hA d off) (buildRunTree L hA d (off + 2 ^ d))

def runMergeTree (r m s : ℕ) : QueryTree (s * 2 ^ m) (2 ^ r) :=
  buildRunTree (runLen r m s) (Nat.two_pow_pos r) r 0

end CorticalMetabolicShutoff

namespace CorticalMetabolicShutoff

/-- Global optimality of 0-information shutoff for all metabolic costs `λ ≥ uMax - uMin`. -/
theorem shutoff_global_opt {n k : ℕ} (t : MetabolicTask n k) (a0 : Fin k)
    (hopt : ∀ a, blindReward t a ≤ blindReward t a0) (lam : ℝ) (hlam : t.uMax - t.uMin ≤ lam)
    (π : Policy n k) :
    metabolicObj t lam π ≤ metabolicObj t lam (pointBlindPolicy a0) := by
  sorry

/-- Strict global optimality of 0-information shutoff over any informative policy for `λ > uMax - uMin`. -/
theorem shutoff_strict_opt {n k : ℕ} (t : MetabolicTask n k) (a0 : Fin k)
    (hopt : ∀ a, blindReward t a ≤ blindReward t a0) (lam : ℝ) (hlam : t.uMax - t.uMin < lam)
    (π : Policy n k) (hpos : 0 < tvInfo t π) :
    metabolicObj t lam π < metabolicObj t lam (pointBlindPolicy a0) := by
  sorry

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
  sorry

/-- Unique global optimality of strictly positive Kalman precision for all finite `λ, σ² > 0`. -/
theorem kalman_precision_unique_opt (lam sigma2 c pi : ℝ) (hlam : 0 < lam) (hsig : 0 < sigma2) :
    kalmanLoss lam sigma2 c (kalmanPrecision lam sigma2) ≤ kalmanLoss lam sigma2 c pi ∧
    (pi ≠ kalmanPrecision lam sigma2 →
      kalmanLoss lam sigma2 c (kalmanPrecision lam sigma2) < kalmanLoss lam sigma2 c pi) := by
  sorry

/-- Arbitrary-run Anti-Shannon Inversion: strictly larger state cardinality and higher action entropy yield strictly smaller optimal query depth and size via contiguous safe-action run merging. -/
theorem anti_shannon_arbitrary_run_inversion (r m s : ℕ) (hr : 2 ≤ r) (hrm : r < m) (hs : 2 ≤ s) :
    2 ^ m < s * 2 ^ m ∧ ∃ T_high : QueryTree (s * 2 ^ m) (2 ^ r), ValidTree (safeHigh r m s) T_high ∧
      ∀ T_low : QueryTree (2 ^ m) 2, ValidTree (safeLow m) T_low →
        shannonEntropy (empProb T_low.eval) < shannonEntropy (empProb T_high.eval) ∧
        T_high.depth < T_low.depth ∧ T_high.size < T_low.size := by
  sorry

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
          T_high.depth < T_low.depth ∧ T_high.size < T_low.size) := by
  sorry

end CorticalMetabolicShutoff
