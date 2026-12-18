import AutomationBottlenecks.Dividend
import AutomationBottlenecks.Impact
import AutomationBottlenecks.Growth

namespace AB
open Filter Topology
noncomputable section

theorem halfTrap : 0 < root 1 1 (-1) (1/2) (1/4) ∧
    ∀ x : ℝ, 0 < x → (F 1 1 (-1) (1/2) (1/4) x = x ↔ x = root 1 1 (-1) (1/2) (1/4)) := by
  apply uniqueRoot (by constructor <;> norm_num)
  norm_num

theorem twoBoom : Tendsto (S 1 1 (1/2)) atTop (𝓝 0) ∧
    Tendsto (W 1 1 (1/2) 1) atTop atTop := by
  have h := fixedBoom (a := 1) (b := 1) (l := 1) (r := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1,h.2.2.2⟩

theorem halfImpact : 0 < score (-1) (1/2) 4 ∧ score (-1) (1/2) 2 < 0 := by
  norm_num [score]

def stock (n : ℕ) : ℝ := n+2
def remnant (n : ℕ) := stock n ^ (-(2 : ℝ))

theorem stockGt : ∀ n, 1 < stock n := by intro n; unfold stock; have : 0 ≤ (n : ℝ) := (by positivity); linarith

theorem stockTop : Tendsto stock atTop atTop := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 2))

theorem corridorWitness :
    Tendsto (share (assigned stock (3/4) (-1) 1) (residual stock (3/4)) stock (-1) 1) atTop (𝓝 0) ∧
    Tendsto (wage (assigned stock (3/4) (-1) 1) (residual stock (3/4)) stock (-1) 1 1) atTop atTop :=
  powerCorridor one_pos one_pos one_pos (by norm_num) stockGt stockTop (by norm_num) (by norm_num)

theorem balancedWitness :
    let A := assigned stock (1/2) (-1) 1
    let e := residual stock (1/2)
    Tendsto (share A e stock (-1) 1) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => output A e stock (-1) 1 n / stock n) atTop (𝓝 (1/2)) ∧
    Tendsto (wage A e stock (-1) 1 1) atTop atTop := by
  have p := powerPath one_pos one_pos (by norm_num : (-1:ℝ) < 0) stockGt stockTop
    (by norm_num : (0:ℝ) < 1/2)
  have t : Tendsto (fun n => eta (-1) (residual stock (1/2) n) (stock n)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      simp only [eta, residual]
      rw [← Real.rpow_add (zero_lt_one.trans (stockGt n))]
      norm_num
  obtain ⟨u,v⟩ := balanced p zero_le_one t
  refine ⟨?_, ?_, balancedWage p one_pos one_pos t⟩
  · norm_num at u
    exact u
  · norm_num [Real.rpow_neg_one] at v
    exact v

theorem dominanceWitness :
    Tendsto (share (assigned stock (1/4) (-1) 1) (residual stock (1/4)) stock (-1) 1) atTop (𝓝 1) ∧
    Tendsto (wage (assigned stock (1/4) (-1) 1) (residual stock (1/4)) stock (-1) 1 1) atTop atTop := by
  apply dominance (powerPath one_pos one_pos (by norm_num) stockGt stockTop (by norm_num))
    one_pos (by norm_num)
  apply ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp stockTop).congr'
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply, eta, residual]
    rw [← Real.rpow_add (zero_lt_one.trans (stockGt n))]
    norm_num

theorem realPath (r : ℝ) (hr : r ≠ 0) (hq : r < 1) :
    Tendsto (wage (fun n => (1-remnant n)^(1-r)*1) remnant stock r 1 1) atTop (𝓝 0) := by
  have he : ∀ n, 0 < remnant n ∧ remnant n < 1 := by
    intro n
    have h := stockGt n
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans h) _, Real.rpow_lt_one_of_one_lt_of_neg h (by norm_num)⟩
  have p := actualPath (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hr hq he
    (fun n => zero_lt_one.trans (stockGt n)) ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp stockTop) stockTop
  apply fun t => (collapse p one_pos 1 t).2.1
  apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp stockTop).congr'
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply, remnant]
    rw [show -(1 : ℝ) = -2+1 by norm_num, Real.rpow_add (zero_lt_one.trans (stockGt n)), Real.rpow_one]

theorem examples :
    Tendsto (wage (fun n => (1-remnant n)^(1-(-1:ℝ))*1) remnant stock (-1) 1 1) atTop (𝓝 0) ∧
    Tendsto (wage (fun n => (1-remnant n)^(1-(1/2:ℝ))*1) remnant stock (1/2) 1 1) atTop (𝓝 0) :=
  ⟨realPath _ (by norm_num) (by norm_num), realPath _ (by norm_num) (by norm_num)⟩

def orbit (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => F 1 1 r (1/2) (1/2) (orbit r n)

theorem criticalExamples :
    Tendsto (orbit (-1)) atTop (𝓝 0) ∧ Tendsto (orbit (1/2)) atTop atTop := by
  have hn : Econ 1 1 (-1) (1/2) (1/2) := by constructor <;> norm_num
  have hp : Econ 1 1 (1/2) (1/2) (1/2) := by constructor <;> norm_num
  exact ⟨(extinction hn (c := orbit (-1)) (by norm_num [orbit]) (fun _ => rfl)
    (by norm_num) (by norm_num)).2.2,
    (takeoff hp (c := orbit (1/2)) (by norm_num [orbit]) (fun _ => rfl)
    (by norm_num) (by norm_num)).2.2⟩

end
end AB
