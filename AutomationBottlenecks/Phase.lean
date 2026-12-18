import AutomationBottlenecks.Limits

namespace AB
open Real Filter Topology
noncomputable section
variable {a b r x y l s d : ℝ}

variable {A e c : ℕ → ℝ} {m : ℝ}

def B (r b u : ℝ) := u^(1-r)*b
def output (A e c : ℕ → ℝ) (r b : ℝ) (n : ℕ) := Y (A n) (B r b (e n)) r (c n)
def share (A e c : ℕ → ℝ) (r b : ℝ) (n : ℕ) := S (A n) (B r b (e n)) r (c n)
def wage (A e c : ℕ → ℝ) (r b l : ℝ) (n : ℕ) := W (A n) (B r b (e n)) r l (c n)

structure Path (A e c : ℕ → ℝ) (a b r : ℝ) : Prop where
  ap : ∀ n, 0 < A n
  ep : ∀ n, 0 < e n
  cp : ∀ n, 0 < c n
  ha : 0 < a
  hb : 0 < b
  hr : r ≠ 0
  hq : r < 1
  ta : Tendsto A atTop (𝓝 a)
  te : Tendsto e atTop (𝓝 0)
  tc : Tendsto c atTop atTop

theorem actualPath (ha : 0 < a) (hb : 0 < b) (hr : r ≠ 0) (hq : r < 1)
    (he : ∀ n, 0 < e n ∧ e n < 1) (hc : ∀ n, 0 < c n)
    (te : Tendsto e atTop (𝓝 0)) (tc : Tendsto c atTop atTop) :
    Path (fun n => (1-e n)^(1-r)*a) e c a b r := by
  refine ⟨fun n => mul_pos (rpow_pos_of_pos (sub_pos.mpr (he n).2) _) ha,
    fun n => (he n).1, hc, ha, hb, hr, hq, ?_, te, tc⟩
  simpa using (((te.const_sub 1).rpow_const (p := 1-r) (.inr (by linarith))).mul_const a)

variable (p : Path A e c a b r)
include p

theorem bp (n : ℕ) : 0 < B r b (e n) := mul_pos (rpow_pos_of_pos (p.ep n) _) p.hb

theorem balanced (hm : 0 ≤ m) (t : Tendsto (fun n => eta r (e n) (c n)) atTop (𝓝 m)) :
    Tendsto (share A e c r b) atTop (𝓝 (m^(1-r)*b/(a+m^(1-r)*b))) ∧
    Tendsto (fun n => output A e c r b n / c n) atTop (𝓝 ((a+m^(1-r)*b)^r⁻¹)) := by
  have ha := p.ha
  have hb := p.hb
  have u := (t.rpow_const (p := 1-r) (.inr (sub_pos.mpr p.hq).le)).mul_const b
  have hd : 0 < a+m^(1-r)*b := by positivity
  constructor
  · apply (u.div (p.ta.add u) hd.ne').congr'
    exact Eventually.of_forall fun n => by
      unfold share B
      rw [normalizedShare (p.cp n), scaling (p.ep n) (p.cp n) p.hq]
      rfl
  · apply ((p.ta.add u).rpow_const (.inl hd.ne')).congr'
    exact Eventually.of_forall fun n => by
      simp only [output]
      rw [ratio (p.ap n) (bp p n) (p.cp n) p.hr]
      unfold B
      rw [scaling (p.ep n) (p.cp n) p.hq]

theorem breach (t : Tendsto (fun n => eta r (e n) (c n)) atTop (𝓝 0)) :
    Tendsto (share A e c r b) atTop (𝓝 0) ∧
    Tendsto (fun n => output A e c r b n / c n) atTop (𝓝 (a^r⁻¹)) := by
  simpa [Real.zero_rpow (sub_pos.mpr p.hq).ne'] using balanced p le_rfl t

theorem substitute (hr : 0 < r) :
    Tendsto (fun n => eta r (e n) (c n)) atTop (𝓝 0) := by
  have w := (tendsto_rpow_neg_atTop (div_pos hr (sub_pos.mpr p.hq))).comp p.tc
  simpa [eta, neg_div, Function.comp_def] using p.te.mul w

theorem finiteZeta (t : Tendsto (fun n => e n*c n) atTop (𝓝 m)) :
    Tendsto (fun n => eta r (e n) (c n)) atTop (𝓝 0) := by
  have h := t.mul ((tendsto_rpow_neg_atTop (one_div_pos.mpr (sub_pos.mpr p.hq))).comp p.tc)
  rw [mul_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply, eta, mul_assoc]
    rw [show -r/(1-r) = 1 + -(1/(1-r)) by have := sub_pos.mpr p.hq; field_simp; ring,
      rpow_add (p.cp n), rpow_one]

theorem stabilization (t : Tendsto (fun n => e n*c n) atTop (𝓝 m)) :
    Tendsto (wage A e c r b l) atTop (𝓝 (b/l*(m*a^r⁻¹)^(1-r))) := by
  have v := (breach p (finiteZeta p t)).2
  apply (((t.mul v).rpow_const (.inr (sub_pos.mpr p.hq).le)).const_mul (b/l)).congr'
  exact Eventually.of_forall fun n => (wageScale (l := l) (r := r) (p.ap n) p.hb (p.ep n) (p.cp n)).symm

theorem corridor (hl : 0 < l) (t : Tendsto (fun n => eta r (e n) (c n)) atTop (𝓝 0))
    (z : Tendsto (fun n => e n*c n) atTop atTop) :
    Tendsto (share A e c r b) atTop (𝓝 0) ∧ Tendsto (wage A e c r b l) atTop atTop := by
  obtain ⟨u,v⟩ := breach p t
  have h := z.atTop_mul_pos (rpow_pos_of_pos p.ha _) v
  refine ⟨u, ?_⟩
  apply (((tendsto_rpow_atTop (sub_pos.mpr p.hq)).comp h).const_mul_atTop (div_pos p.hb hl)).congr'
  exact Eventually.of_forall fun n => (wageScale (l := l) (r := r) (p.ap n) p.hb (p.ep n) (p.cp n)).symm

theorem abundant (hr : r < 0) : Tendsto (output A e c r b) atTop atTop := by
  have q := sub_pos.mpr p.hq
  have u := p.ta.mul ((show Tendsto (fun x : ℝ => x^r) atTop (𝓝 0) by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp p.tc)
  have v := u.add ((p.te.rpow_const (.inr q.le)).mul_const b)
  rw [zero_rpow q.ne', zero_mul, mul_zero, add_zero] at v
  apply (tendsto_rpow_neg_nhdsGT_zero (inv_lt_zero.mpr hr)).comp
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨v, Eventually.of_forall fun n => add_pos
    (mul_pos (p.ap n) (rpow_pos_of_pos (p.cp n) _)) (bp p n)⟩

theorem dominance (hl : 0 < l) (hr : r < 0)
    (t : Tendsto (fun n => eta r (e n) (c n)) atTop atTop) :
    Tendsto (share A e c r b) atTop (𝓝 1) ∧ Tendsto (wage A e c r b l) atTop atTop := by
  have u := ((tendsto_rpow_atTop (sub_pos.mpr p.hq)).comp t).atTop_mul_const p.hb
  have v := (p.ta.div_atTop u).add_const 1
  rw [zero_add] at v
  have w : Tendsto (share A e c r b) atTop (𝓝 1) := by
    have j := v.inv₀ one_ne_zero
    rw [inv_one] at j
    apply j.congr'
    exact Eventually.of_forall fun n => by
      unfold share B
      rw [normalizedShare (p.cp n), scaling (p.ep n) (p.cp n) p.hq]
      simp only [Function.comp_apply]
      have h : 0 < eta r (e n) (c n) ^ (1-r)*b :=
        mul_pos (rpow_pos_of_pos (mul_pos (p.ep n) (rpow_pos_of_pos (p.cp n) _)) _) p.hb
      rw [div_add_one h.ne', inv_div]
  refine ⟨w, ?_⟩
  apply ((w.pos_mul_atTop one_pos (abundant p hr)).atTop_div_const hl).congr'
  exact Eventually.of_forall fun n => (div_eq_iff hl.ne').mpr
    (accounts (p.ap n) (bp p n) (p.cp n) hl p.hr).1.symm


theorem balancedWage (hl : 0 < l) (hm : 0 < m)
    (t : Tendsto (fun n => eta r (e n) (c n)) atTop (𝓝 m)) :
    Tendsto (wage A e c r b l) atTop atTop := by
  obtain ⟨u,v⟩ := balanced p hm.le t
  have ha := p.ha
  have hb := p.hb
  have g : Tendsto (output A e c r b) atTop atTop := by
    apply (v.pos_mul_atTop (by positivity) p.tc).congr'
    exact Eventually.of_forall fun n => div_mul_cancel₀ _ (p.cp n).ne'
  apply ((u.pos_mul_atTop (by positivity) g).atTop_div_const hl).congr'
  exact Eventually.of_forall fun n => (div_eq_iff hl.ne').mpr
    (accounts (p.ap n) (bp p n) (p.cp n) hl p.hr).1.symm

end
end AB

