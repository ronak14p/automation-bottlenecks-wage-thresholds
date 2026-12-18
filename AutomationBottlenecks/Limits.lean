import AutomationBottlenecks.Core

namespace AB
open Real Filter Topology
noncomputable section
variable {a b r x y l s d : ℝ}

theorem ceiling (ha : 0 < a) (hb : 0 < b) (hr : r < 0) (hx : 0 < x) :
    Y a b r x < b^r⁻¹ :=
  rpow_lt_rpow_of_neg hb (lt_add_of_pos_left _ (by positivity)) (inv_lt_zero.mpr hr)

theorem trapLimits (hb : 0 < b) (hr : r < 0) :
    Tendsto (Y a b r) atTop (𝓝 (b^r⁻¹)) ∧ Tendsto (S a b r) atTop (𝓝 1) ∧
    Tendsto (W a b r l) atTop (𝓝 (b^r⁻¹/l)) := by
  have t : Tendsto (fun x : ℝ => x^r) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hr)
  have u : Tendsto (fun x : ℝ => a*x^r+b) atTop (𝓝 b) := by
    simpa using (t.const_mul a).add_const b
  have v : Tendsto (Y a b r) atTop (𝓝 (b^r⁻¹)) := u.rpow_const (.inl hb.ne')
  refine ⟨v, ?_, ?_⟩
  · have z := (tendsto_const_nhds (x := b)).div u hb.ne'
    rw [div_self hb.ne'] at z
    exact z
  · have w := (v.rpow_const (p := 1-r) (.inl (by positivity))).const_mul (b/l)
    rw [rpow_sub (by positivity : 0 < b^r⁻¹), rpow_one, rpow_inv_rpow hb.le hr.ne,
      show b/l*(b^r⁻¹/b) = b^r⁻¹/l by rw [div_mul_div_comm, mul_comm b,
        mul_div_mul_right _ _ hb.ne']] at w
    exact w

theorem normalizedShare (hx : 0 < x) :
    S a b r x = (b/x^r)/(a+b/x^r) := by
  unfold S
  rw [show a+b/x^r = (a*x^r+b)/x^r by field_simp, div_div_div_cancel_right₀ (by positivity)]

theorem fixedBoom (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hr : 0 < r) (hq : r < 1) :
    Tendsto (S a b r) atTop (𝓝 0) ∧
    Tendsto (fun x => S a b r x * x^r) atTop (𝓝 (b/a)) ∧
    Tendsto (fun x => W a b r l x / x^(1-r)) atTop (𝓝 (b/l*(a^r⁻¹)^(1-r))) ∧
    Tendsto (W a b r l) atTop atTop := by
  have t := tendsto_rpow_atTop hr
  have u := (tendsto_const_nhds (x := b)).div_atTop t
  have v : Tendsto (fun x : ℝ => a+b/x^r) atTop (𝓝 a) := by simpa using u.const_add a
  have w : Tendsto (fun x => W a b r l x / x^(1-r)) atTop (𝓝 (b/l*(a^r⁻¹)^(1-r))) := by
    apply Tendsto.congr' _ (((v.rpow_const (.inl ha.ne')).rpow_const (.inl (by positivity))).const_mul _)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    unfold W
    rw [← ratio ha hb hx hr.ne', div_rpow (positive ha hb hx).le hx.le, mul_div_assoc]
  refine ⟨?_, ?_, w, ?_⟩
  · have z := u.div v ha.ne'
    rw [zero_div] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (normalizedShare hx).symm
  · apply ((tendsto_const_nhds (x := b)).div v ha.ne').congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [normalizedShare hx]
    simp only [Pi.div_apply]
    field_simp
  · apply (w.pos_mul_atTop (by positivity) (tendsto_rpow_atTop (sub_pos.mpr hq))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_mul_cancel₀ _ (by positivity)

def eta (r e x : ℝ) := e * x ^ (-r/(1-r))

theorem scaling (he : 0 < y) (hx : 0 < x) (hq : r < 1) :
    y^(1-r)*b / x^r = eta r y x ^ (1-r)*b := by
  unfold eta
  rw [mul_rpow he.le (by positivity), ← rpow_mul hx.le,
    div_mul_cancel₀ _ (sub_pos.mpr hq).ne', rpow_neg hx.le]
  ring

theorem wageScale (ha : 0 < a) (hb : 0 < b) (he : 0 < y) (hx : 0 < x) :
    W a (y^(1-r)*b) r l x = b/l*((y*x)*(Y a (y^(1-r)*b) r x/x))^(1-r) := by
  rw [mul_assoc, mul_div_cancel₀ _ hx.ne', mul_rpow he.le (positive ha (by positivity) hx).le]
  unfold W
  ring

theorem globalEnvelope (ha : 0 < a) (hu : 0 < x) (hq : r < 1) (hl : 0 < l) (hb : 0 < b)
    (hy : 0 < y) :
    let m := max a x
    let lo := min (m^r⁻¹) ((2*m)^r⁻¹)
    let hi := max (m^r⁻¹) ((2*m)^r⁻¹)
    x/(2*m) ≤ x/(a+x) ∧ x/(a+x) ≤ x/m ∧
    lo ≤ (a+x)^r⁻¹ ∧ (a+x)^r⁻¹ ≤ hi ∧
    b/l*(y*lo)^(1-r) ≤ b/l*(y*(a+x)^r⁻¹)^(1-r) ∧
    b/l*(y*(a+x)^r⁻¹)^(1-r) ≤ b/l*(y*hi)^(1-r) := by
  dsimp only
  have hm := ha.trans_le (le_max_left a x)
  have g : max a x ≤ a+x := max_le (by linarith) (by linarith)
  have f : a+x ≤ 2*max a x := by linarith [le_max_left a x, le_max_right a x]
  have h : min ((max a x)^r⁻¹) ((2*max a x)^r⁻¹) ≤ (a+x)^r⁻¹ ∧
      (a+x)^r⁻¹ ≤ max ((max a x)^r⁻¹) ((2*max a x)^r⁻¹) := by
    rcases le_total 0 r⁻¹ with p|p
    · exact ⟨min_le_of_left_le (rpow_le_rpow hm.le g p),
        le_max_of_le_right (rpow_le_rpow (by positivity) f p)⟩
    exact ⟨min_le_of_right_le (rpow_le_rpow_of_nonpos (by positivity) f p),
      le_max_of_le_left (rpow_le_rpow_of_nonpos hm g p)⟩
  exact ⟨div_le_div_of_nonneg_left hu.le (by positivity) f, div_le_div_of_nonneg_left hu.le hm g, h.1, h.2,
    mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left h.1 hy.le) (sub_pos.mpr hq).le) (by positivity),
    mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left h.2 hy.le) (sub_pos.mpr hq).le) (by positivity)⟩

theorem finiteBounds (ha : 0 < a) (hb : 0 < b) (he : 0 < y) (hx : 0 < x)
    (hl : 0 < l) (hr : r ≠ 0) (hq : r < 1) :
    let u := y^(1-r)*b/x^r
    let v := Y a (y^(1-r)*b) r x / x
    let m := max a u
    let lo := min (m^r⁻¹) ((2*m)^r⁻¹)
    let hi := max (m^r⁻¹) ((2*m)^r⁻¹)
    u/(2*m) ≤ S a (y^(1-r)*b) r x ∧ S a (y^(1-r)*b) r x ≤ u/m ∧
    lo ≤ v ∧ v ≤ hi ∧
    b/l*(y*x*lo)^(1-r) ≤ W a (y^(1-r)*b) r l x ∧
    W a (y^(1-r)*b) r l x ≤ b/l*(y*x*hi)^(1-r) := by
  dsimp only
  rw [normalizedShare hx, wageScale ha hb he hx, ratio ha (by positivity) hx hr]
  exact globalEnvelope ha (by positivity) hq hl hb (by positivity)

theorem envelope (ha : 0 < a) (hb : 0 < b) (he : 0 < y) (hx : 0 < x)
    (hl : 0 < l) (hr : r ≠ 0) (hq : r < 1) (hg : y^(1-r)*b/x^r ≤ a) :
    let u := y^(1-r)*b/x^r
    let v := Y a (y^(1-r)*b) r x / x
    let lo := min (a^r⁻¹) ((2*a)^r⁻¹)
    let hi := max (a^r⁻¹) ((2*a)^r⁻¹)
    u/(2*a) ≤ S a (y^(1-r)*b) r x ∧ S a (y^(1-r)*b) r x ≤ u/a ∧
    lo ≤ v ∧ v ≤ hi ∧
    b/l*(y*x*lo)^(1-r) ≤ W a (y^(1-r)*b) r l x ∧
    W a (y^(1-r)*b) r l x ≤ b/l*(y*x*hi)^(1-r) := by
  simpa only [max_eq_left hg] using finiteBounds ha hb he hx hl hr hq

end
end AB

