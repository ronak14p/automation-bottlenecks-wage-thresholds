import AutomationBottlenecks.Phase

namespace AB
open Real Filter Topology
noncomputable section
variable {a b r x y l s d : ℝ}

def tax (w k f : ℝ) := max 0 ((f-w)/k)

theorem minimumRate (w k f u : ℝ) (hk : 0 < k) :
    tax w k f ≤ u ↔ 0 ≤ u ∧ f ≤ w+u*k := by
  rw [tax, max_le_iff, div_le_iff₀ hk, sub_le_iff_le_add', add_comm w]

theorem feasible (w k f : ℝ) (hk : 0 < k) :
    tax w k f ≤ 1 ↔ f ≤ w+k := by
  simp [minimumRate w k f 1 hk]

variable {A e c : ℕ → ℝ}
def rent (A e c : ℕ → ℝ) (r b l : ℝ) (n : ℕ) :=
  (1-share A e c r b n)*(output A e c r b n/l)

theorem rentPos (p : Path A e c a b r) (hl : 0 < l) (n : ℕ) :
    0 < rent A e c r b l n := by
  have ha := p.ap n
  have hb := bp p n
  have hc := p.cp n
  exact mul_pos (sub_pos.mpr ((div_lt_one (by positivity : 0 < A n*c n^r+B r b (e n))).mpr
    (lt_add_of_pos_left _ (by positivity)))) (div_pos (positive ha hb hc) hl)

theorem collapse (p : Path A e c a b r) (hl : 0 < l) (f : ℝ)
    (t : Tendsto (fun n => e n*c n) atTop (𝓝 0)) :
    Tendsto (share A e c r b) atTop (𝓝 0) ∧ Tendsto (wage A e c r b l) atTop (𝓝 0) ∧
    Tendsto (fun n => output A e c r b n/l) atTop atTop ∧
    Tendsto (rent A e c r b l) atTop atTop ∧
    Tendsto (fun n => tax (wage A e c r b l n) (rent A e c r b l n) f) atTop (𝓝 0) := by
  obtain ⟨u,v⟩ := breach p (finiteZeta p t)
  have w := stabilization (l := l) p t
  rw [zero_mul, zero_rpow (sub_pos.mpr p.hq).ne', mul_zero] at w
  have g : Tendsto (fun n => output A e c r b n/l) atTop atTop := by
    apply ((v.pos_mul_atTop (rpow_pos_of_pos p.ha _) p.tc).atTop_div_const hl).congr'
    exact Eventually.of_forall fun n => congrArg (· / l) (div_mul_cancel₀ _ (p.cp n).ne')
  have h := u.const_sub 1
  rw [sub_zero] at h
  have j : Tendsto (rent A e c r b l) atTop atTop := h.pos_mul_atTop one_pos g
  refine ⟨u,w,g,j,?_⟩
  have q := (tendsto_const_nhds (x := (0 : ℝ))).max ((w.const_sub f).div_atTop j)
  rw [max_self] at q
  exact q

theorem interior (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    0 < x^(1-r)*b/(a+x^(1-r)*b) ∧ x^(1-r)*b/(a+x^(1-r)*b) < 1 :=
  ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ ha)⟩

theorem gap (hs : 0 < s) (hr : r = 1-1/s) :
    -r/(1-r) = 1-s ∧ 1-(1-s) = s ∧ ∃ u : ℝ, 1-s < u ∧ u < 1 := by
  subst r
  refine ⟨?_, by ring, 1-s/2, by linarith, by linarith⟩
  rw [sub_sub_cancel]
  field_simp
  ring

theorem powers (hc : ∀ n, 0 < c n) (tc : Tendsto c atTop atTop)
    (hx : 0 < x) (hg : -r/(1-r) < x) (hu : x < 1) :
    Tendsto (fun n => c n ^ (-x)) atTop (𝓝 0) ∧
    Tendsto (fun n => eta r (c n ^ (-x)) (c n)) atTop (𝓝 0) ∧
    Tendsto (fun n => c n ^ (-x)*c n) atTop atTop := by
  refine ⟨(tendsto_rpow_neg_atTop hx).comp tc, ?_, ?_⟩
  · apply ((tendsto_rpow_neg_atTop (sub_pos.mpr hg)).comp tc).congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply, eta, ← rpow_add (hc n), neg_sub]
      ring_nf
  · apply ((tendsto_rpow_atTop (sub_pos.mpr hu)).comp tc).congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply, show 1-x = -x+1 by ring, rpow_add (hc n), rpow_one]


def residual (c : ℕ → ℝ) (x : ℝ) (n : ℕ) := c n ^ (-x)
def assigned (c : ℕ → ℝ) (x r a : ℝ) (n : ℕ) := (1-residual c x n)^(1-r)*a

theorem powerPath (ha : 0 < a) (hb : 0 < b) (hr : r < 0)
    (hc : ∀ n, 1 < c n) (tc : Tendsto c atTop atTop) (hx : 0 < x) :
    Path (assigned c x r a) (residual c x) c a b r := by
  have hp := fun n => zero_lt_one.trans (hc n)
  exact actualPath ha hb hr.ne (hr.trans zero_lt_one)
    (fun n => ⟨rpow_pos_of_pos (hp n) _, rpow_lt_one_of_one_lt_of_neg (hc n) (neg_lt_zero.mpr hx)⟩)
    hp ((tendsto_rpow_neg_atTop hx).comp tc) tc

theorem powerCorridor (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hr : r < 0)
    (hc : ∀ n, 1 < c n) (tc : Tendsto c atTop atTop)
    (hg : -r/(1-r) < x) (hu : x < 1) :
    Tendsto (share (assigned c x r a) (residual c x) c r b) atTop (𝓝 0) ∧
    Tendsto (wage (assigned c x r a) (residual c x) c r b l) atTop atTop := by
  have hx := (div_pos (neg_pos.mpr hr) (sub_pos.mpr (hr.trans zero_lt_one))).trans hg
  have h := powers (fun n => zero_lt_one.trans (hc n)) tc hx hg hu
  exact corridor (powerPath ha hb hr hc tc hx) hl h.2.1 h.2.2

theorem coefficient (hx : 0 < x) (hy : 0 < y) (hr : r ≠ 0) :
    (x^(1-r)*y^r)^r⁻¹ = x^((1-r)/r)*y := by
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hx.le, div_eq_mul_inv,
    rpow_rpow_inv hy.le hr]

theorem wageConstant (hx : 0 < x) (hy : 0 < y) (hl : 0 < l) (hm : 0 ≤ a) (hr : r ≠ 0) :
    (y*l)^r/l*(a*(x^r)^r⁻¹)^(1-r) = y*(x*a/(y*l))^(1-r) := by
  rw [rpow_rpow_inv hx.le hr, div_rpow (by positivity) (by positivity),
    rpow_sub (mul_pos hy hl), rpow_one, mul_comm x]
  field_simp

theorem shareConverse (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    a*S a b r x/(1-S a b r x) = b/x^r := by
  have h : 0 < a*x^r+b := by positivity
  unfold S
  rw [show 1-b/(a*x^r+b) = a*x^r/(a*x^r+b) by field_simp; ring]
  field_simp

theorem exactBreach (p : Path A e c a b r) :
    Tendsto (share A e c r b) atTop (𝓝 0) ↔
    Tendsto (fun n => eta r (e n) (c n)) atTop (𝓝 0) := by
  refine ⟨fun t => ?_, fun t => (breach p t).1⟩
  have h := (((p.ta.mul t).div (t.const_sub 1) (by norm_num)).div_const b).rpow_const
    (p := (1-r)⁻¹) (.inr (inv_pos.mpr (sub_pos.mpr p.hq)).le)
  rw [mul_zero, zero_div, zero_div, zero_rpow (inv_pos.mpr (sub_pos.mpr p.hq)).ne'] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    simp only [Pi.div_apply, share]
    rw [shareConverse (p.ap n) (bp p n) (p.cp n)]
    unfold B
    rw [scaling (p.ep n) (p.cp n) p.hq, mul_div_cancel_right₀ _ p.hb.ne',
      rpow_rpow_inv (x := eta r (e n) (c n)) (mul_pos (p.ep n) (rpow_pos_of_pos (p.cp n) _)).le (sub_pos.mpr p.hq).ne']


theorem exactCollapse (p : Path A e c a b r) (hl : 0 < l)
    (u : Tendsto (share A e c r b) atTop (𝓝 0)) :
    Tendsto (wage A e c r b l) atTop (𝓝 0) ↔
    Tendsto (fun n => e n*c n) atTop (𝓝 0) := by
  refine ⟨fun t => ?_, fun t => (collapse p hl 1 t).2.1⟩
  have v := (breach p ((exactBreach p).mp u)).2
  have hp := div_pos p.hb hl
  have q := sub_pos.mpr p.hq
  have h := ((t.div_const (b/l)).rpow_const (p := (1-r)⁻¹) (.inr (inv_pos.mpr q).le)).div
    v (rpow_pos_of_pos p.ha _).ne'
  rw [zero_div, zero_rpow (inv_pos.mpr q).ne', zero_div] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    have g := div_pos (positive (r := r) (p.ap n) (bp p n) (p.cp n)) (p.cp n)
    unfold B at g
    simp only [Pi.div_apply, wage, output, B]
    rw [wageScale (p.ap n) p.hb (p.ep n) (p.cp n), mul_div_cancel_left₀ _ hp.ne',
      rpow_rpow_inv (mul_pos (mul_pos (p.ep n) (p.cp n)) g).le q.ne', mul_div_cancel_right₀ _ g.ne']

end
end AB

