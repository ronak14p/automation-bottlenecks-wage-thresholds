import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AB
open Real Filter Topology
noncomputable section

def Y (a b r x : ℝ) := (a * x ^ r + b) ^ r⁻¹
def S (a b r x : ℝ) := b / (a * x ^ r + b)
def W (a b r l x : ℝ) := b / l * Y a b r x ^ (1-r)
def MP (a b r x : ℝ) := a * x ^ (r-1) * Y a b r x ^ (1-r)

variable {a b r x y l : ℝ}

theorem positive (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) : 0 < Y a b r x := by
  unfold Y
  positivity

theorem power (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hr : r ≠ 0) :
    Y a b r x ^ r = a * x ^ r + b :=
  rpow_inv_rpow (by positivity) hr

theorem marginal (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hr : r ≠ 0) :
    HasDerivAt (Y a b r) (MP a b r x) x := by
  have hp : 0 < a * x ^ r + b := by positivity
  have h := ((((hasDerivAt_id' x).rpow_const (p := r) (.inl hx.ne')).const_mul a).add_const b).rpow_const
    (p := r⁻¹) (.inl hp.ne')
  unfold MP Y
  rw [← rpow_mul hp.le, show r⁻¹ * (1-r) = r⁻¹ - 1 by field_simp]
  convert h using 1
  field_simp

theorem payment (hx : 0 < x) :
    MP a b r x * x = a * x ^ r * Y a b r x ^ (1-r) := by
  unfold MP
  rw [rpow_sub hx, rpow_one]
  field_simp

theorem laborMarginal (ha : 0 < a) (hd : 0 < b) (hx : 0 < x) (hl : 0 < l) (hr : r ≠ 0) :
    HasDerivAt (fun u => Y a (b*u^r) r x) (W a (b*l^r) r l x) l := by
  have h := marginal hd (show 0 < a*x^r by positivity) hl hr
  unfold W MP Y at *
  simpa only [add_comm (b * _), rpow_sub hl, rpow_one, ← mul_div_assoc] using h

theorem accounts (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hl : 0 < l) (hr : r ≠ 0) :
    W a b r l x * l = S a b r x * Y a b r x ∧
    MP a b r x * x = (1-S a b r x) * Y a b r x ∧
    W a b r l x * l + MP a b r x * x = Y a b r x := by
  have hp := positive (r := r) ha hb hx
  have hd : 0 < a*x^r+b := by positivity
  rw [payment hx]
  unfold W S
  rw [rpow_sub hp, rpow_one, power ha hb hx hr]
  constructor
  · field_simp
  constructor <;> field_simp <;> ring

theorem scale (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hr : r ≠ 0) :
    Y a (b*y^r) r (y*x) = y * Y a b r x := by
  unfold Y
  rw [mul_rpow hy.le hx.le, show a*(y^r*x^r)+b*y^r = y^r*(a*x^r+b) by ring,
    mul_rpow (by positivity) (by positivity), rpow_rpow_inv hy.le hr]

theorem rising (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h : x < y) (hr : r ≠ 0) :
    Y a b r x < Y a b r y := by
  unfold Y
  rcases hr.lt_or_gt with hn | hp
  · exact rpow_lt_rpow_of_neg (by have := hx.trans h; positivity)
      (add_lt_add_left (mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hx h hn) ha) _) (inv_lt_zero.mpr hn)
  · exact rpow_lt_rpow (by positivity)
      (add_lt_add_left (mul_lt_mul_of_pos_left (rpow_lt_rpow hx.le h hp) ha) _) (inv_pos.mpr hp)

theorem wageRises (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h : x < y) (hl : 0 < l)
    (hr : r ≠ 0) (hq : r < 1) : W a b r l x < W a b r l y :=
  mul_lt_mul_of_pos_left (rpow_lt_rpow (positive ha hb hx).le (rising ha hb hx h hr)
    (sub_pos.mpr hq)) (div_pos hb hl)

theorem shareOrder (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h : x < y) :
    (0 < r → S a b r y < S a b r x) ∧ (r < 0 → S a b r x < S a b r y) := by
  have hy := hx.trans h
  constructor
  · intro hr
    exact div_lt_div_of_pos_left hb (by positivity)
      (add_lt_add_left (mul_lt_mul_of_pos_left (rpow_lt_rpow hx.le h hr) ha) _)
  · intro hr
    exact div_lt_div_of_pos_left hb (by positivity)
      (add_lt_add_left (mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hx h hr) ha) _)

theorem ratio (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hr : r ≠ 0) :
    Y a b r x / x = (a + b / x^r) ^ r⁻¹ := by
  unfold Y
  rw [show a+b/x^r = (a*x^r+b)/x^r by field_simp,
    div_rpow (by positivity) (by positivity), rpow_rpow_inv hx.le hr]

end
end AB
