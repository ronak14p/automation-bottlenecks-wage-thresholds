import AutomationBottlenecks.Core

namespace AB
open Real Filter Topology
noncomputable section
variable {a b r x y l s d : ℝ}

variable {t z : ℝ}

def score (r t z : ℝ) :=
  (1-r)*(((1-t)-r)*z^r-(1-t))/(r*(1-t)*(t*z^r+(1-t)))

def cutoff (r t : ℝ) := ((1-t)/(1-t-r))^r⁻¹

theorem intensity (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (he : t < 1) :
    t^((1-r)-1)*x^r = ((x/t)/(y/(1-t)))^r * ((1-t)^((1-r)-1)*y^r) := by
  have ep := sub_pos.mpr he
  rw [show 1-r-1 = -r by ring, rpow_neg ht.le, rpow_neg ep.le,
    div_rpow (by positivity) (by positivity), div_rpow hx.le ht.le, div_rpow hy.le ep.le]
  field_simp

theorem impact (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (he : t < 1) (hl : 0 < l)
    (hr : r ≠ 0) :
    HasDerivAt (fun u => log (W (u^(1-r)*x^r) ((1-u)^(1-r)*y^r) r l 1))
      (score r t ((x/t)/(y/(1-t)))) t := by
  have ep := sub_pos.mpr he
  have g := hasDerivAt_id' t
  have f := g.const_sub 1
  have d := ((g.rpow_const (p := 1-r) (.inl ht.ne')).mul_const (x^r)).add
    ((f.rpow_const (p := 1-r) (.inl ep.ne')).mul_const (y^r))
  have hd : 0 < t^(1-r)*x^r + (1-t)^(1-r)*y^r := by positivity
  have h := (((f.log ep.ne').const_mul (1-r)).add_const (log (y^r/l))).add
    ((d.log hd.ne').const_mul ((1-r)/r))
  have k := h.congr_of_eventuallyEq (f₁ := fun u => log (W (u^(1-r)*x^r) ((1-u)^(1-r)*y^r) r l 1)) (by
    filter_upwards [lt_mem_nhds ht, gt_mem_nhds he] with u hu hv
    have ut : 0 < u := hu
    have eu : 0 < 1-u := sub_pos.mpr hv
    simp only [Pi.add_apply, W, Y, one_rpow, mul_one]
    rw [mul_div_assoc, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow eu, log_rpow (by positivity), log_rpow (by positivity)]
    ring)
  convert k using 1
  all_goals try rfl
  simp only [Pi.add_apply, one_mul, neg_mul]
  have alg (v w : ℝ) (hv : 0 < v) (hw : 0 < w) :
      (1-r)*((1-t-r)*v-(1-t))/(r*(1-t)*(t*v+(1-t))) =
      (1-r)*(-1/(1-t))+(1-r)/r*(((1-r)*(v*w) - (1-r)*w)/(t*(v*w)+(1-t)*w)) := by
    rw [show t*(v*w)+(1-t)*w = (t*v+(1-t))*w by ring]
    field_simp
    ring
  have eq (u v : ℝ) (hu : 0 < u) : u^(1-r)*v = u*(u^(1-r-1)*v) := by
    rw [rpow_sub hu (1-r) 1, rpow_one]
    field_simp
  unfold score
  rw [eq t _ ht, eq (1-t) _ ep]
  have j := intensity (r := r) hx hy ht he
  simp only [mul_assoc, j, ← sub_eq_add_neg]
  simpa only [mul_assoc, sub_eq_add_neg] using alg (((x/t)/(y/(1-t)))^r)
    ((1-t)^(1-r-1)*y^r) (by positivity) (by positivity)

theorem signRule (ht : 0 < t) (he : t < 1) (hz : 0 < z) (hr : r ≠ 0) (hg : r < 1-t) :
    (0 < score r t z ↔ cutoff r t < z) ∧
    (score r t z < 0 ↔ z < cutoff r t) ∧
    (score r t z = 0 ↔ z = cutoff r t) := by
  have ep := sub_pos.mpr he
  have hp := sub_pos.mpr hg
  have hq : 0 < 1-r := by linarith
  have h : 0 < cutoff r t := by unfold cutoff; positivity
  have eq : cutoff r t ^ r = (1-t)/(1-t-r) := rpow_inv_rpow (by positivity) hr
  have u : (0 < score r t z ↔ cutoff r t < z) ∧ (score r t z < 0 ↔ z < cutoff r t) := by
    unfold score
    rcases hr.lt_or_gt with hn|hn
    · have dn : r*(1-t)*(t*z^r+(1-t)) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn ep) (by positivity)
      rw [← rpow_lt_rpow_iff_of_neg hz h hn, ← rpow_lt_rpow_iff_of_neg h hz hn, eq,
        lt_div_iff₀ hp, div_lt_iff₀ hp, lt_div_iff_of_neg dn, div_lt_iff_of_neg dn,
        zero_mul, ← mul_zero (1-r), mul_lt_mul_iff_right₀ hq, mul_lt_mul_iff_right₀ hq, mul_comm (1-t-r)]
      constructor <;> constructor <;> intro g <;> linarith
    · rw [← rpow_lt_rpow_iff h.le hz.le hn, ← rpow_lt_rpow_iff hz.le h.le hn, eq,
        lt_div_iff₀ hp, div_lt_iff₀ hp, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity),
        zero_mul, ← mul_zero (1-r), mul_lt_mul_iff_right₀ hq, mul_lt_mul_iff_right₀ hq, mul_comm (1-t-r)]
      constructor <;> constructor <;> intro g <;> linarith
  exact ⟨u.1, u.2, by rw [le_antisymm_iff, le_antisymm_iff (a := z), ← not_lt, ← not_lt,
    u.1, u.2, not_lt, not_lt]⟩

theorem alwaysFalls (ht : 0 < t) (he : t < 1) (hz : 0 < z) (hq : r < 1) (hg : 1-t ≤ r) :
    score r t z < 0 := by
  have ep := sub_pos.mpr he
  have hr := ep.trans_le hg
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hq)
    (sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg)
      (rpow_pos_of_pos hz _).le).trans_lt ep))) (by positivity)


def logCD (x y l t : ℝ) := log (1-t) - log l +
  t*(log x-log t)+(1-t)*(log y-log (1-t))

theorem cobb (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (he : t < 1) (l : ℝ) :
    HasDerivAt (logCD x y l) (log ((x/t)/(y/(1-t))) - 1/(1-t)) t := by
  have ep := sub_pos.mpr he
  have g := hasDerivAt_id' t
  have f := g.const_sub 1
  have h := (((f.log ep.ne').sub_const (log l)).add
    (g.mul ((g.log ht.ne').const_sub (log x)))).add
    (f.mul ((f.log ep.ne').const_sub (log y)))
  rw [log_div (by positivity) (by positivity), log_div hx.ne' ht.ne', log_div hy.ne' ep.ne']
  convert h using 1
  all_goals try rfl
  field_simp
  ring

theorem cobbSign (hz : 0 < z) (y : ℝ) :
    (0 < log z - y ↔ exp y < z) ∧ (log z - y < 0 ↔ z < exp y) ∧
    (log z - y = 0 ↔ z = exp y) := by
  rw [sub_pos, sub_neg, sub_eq_zero, ← exp_lt_exp, exp_log hz,
    ← exp_lt_exp (x := log z), exp_log hz, ← exp_eq_exp (x := log z), exp_log hz]
  simp

end
end AB

