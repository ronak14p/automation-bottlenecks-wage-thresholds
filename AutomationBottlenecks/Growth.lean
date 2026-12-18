import AutomationBottlenecks.Limits

namespace AB
open Real Filter Topology
noncomputable section
variable {a b r x y l s d : ℝ}

def F (a b r s d x : ℝ) := (1-d)*x+s*Y a b r x
def root (a b r s d : ℝ) := (b / ((d/s)^r-a)) ^ r⁻¹

structure Econ (a b r s d : ℝ) : Prop where
  A : 0 < a
  B : 0 < b
  R : r ≠ 0
  K : 0 < s
  D : 0 < d
  U : d < 1

variable (h : Econ a b r s d)
include h

theorem down (hx : 0 < x) (hxy : x < y) :
    Y a b r y / y < Y a b r x / x := by
  have hy := hx.trans hxy
  have ha := h.A
  have hb := h.B
  rw [ratio ha hb hx h.R, ratio ha hb hy h.R]
  rcases h.R.lt_or_gt with hn|hp
  · exact rpow_lt_rpow_of_neg (by positivity) (add_lt_add_right
      (div_lt_div_of_pos_left hb (by positivity) (rpow_lt_rpow_of_neg hx hxy hn)) _) (inv_lt_zero.mpr hn)
  · exact rpow_lt_rpow (by positivity) (add_lt_add_right
      (div_lt_div_of_pos_left hb (by positivity) (rpow_lt_rpow hx.le hxy hp)) _) (inv_pos.mpr hp)

theorem fixed (hx : 0 < x) :
    F a b r s d x = x ↔ Y a b r x / x = d/s := by
  have hs := h.K
  unfold F
  rw [div_eq_div_iff hx.ne' hs.ne']
  constructor <;> intro hw <;> linarith

theorem uniqueRoot (hg : a < (d/s)^r) :
    0 < root a b r s d ∧ ∀ x : ℝ, 0 < x → (F a b r s d x = x ↔ x = root a b r s d) := by
  have hb := h.B
  have hd := div_pos h.D h.K
  have ht := sub_pos.mpr hg
  have hp : 0 < root a b r s d := by unfold root; positivity
  have he : Y a b r (root a b r s d) / root a b r s d = d/s := by
    rw [ratio h.A hb hp h.R]
    unfold root
    rw [rpow_inv_rpow (by positivity) h.R, div_div_eq_mul_div, mul_div_cancel_left₀ _ hb.ne',
      add_sub_cancel, rpow_rpow_inv hd.le h.R]
  refine ⟨hp, fun u hu => ?_⟩
  rw [fixed h hu, ← he]
  constructor
  · intro e
    exact le_antisymm (le_of_not_gt fun g => (down h hp g).ne e)
      (le_of_not_gt fun g => (down h hu g).ne e.symm)
  · exact fun e => by rw [e]

theorem stepOrder (hx : 0 < x) (hxy : x ≤ y) : F a b r s d x ≤ F a b r s d y := by
  rcases hxy.eq_or_lt with e|g
  · rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left g.le (sub_pos.mpr h.U).le)
    (mul_le_mul_of_nonneg_left (rising h.A h.B hx g h.R).le h.K.le)

variable {c : ℕ → ℝ} (hc : 0 < c 0) (recn : ∀ n, c (n+1) = F a b r s d (c n))
include hc recn

theorem pathPos (n : ℕ) : 0 < c n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [recn]
    exact add_pos (mul_pos (sub_pos.mpr h.U) ih) (mul_pos h.K (positive h.A h.B ih))

omit hc in
theorem limitFixed (hx : 0 < x) (ht : Tendsto c atTop (𝓝 x)) : F a b r s d x = x := by
  have hy := (marginal h.A h.B hx h.R).continuousAt.tendsto.comp ht
  have hf : Tendsto (fun n => F a b r s d (c n)) atTop (𝓝 (F a b r s d x)) :=
    (ht.const_mul (1-d)).add (hy.const_mul s)
  exact tendsto_nhds_unique hf (by simp only [← recn]; exact ht.comp (tendsto_add_atTop_nat 1))

theorem attraction (hg : a < (d/s)^r) :
    (Monotone c ∨ Antitone c) ∧ BddAbove (Set.range c) ∧
    Tendsto c atTop (𝓝 (root a b r s d)) := by
  obtain ⟨hp, hu⟩ := uniqueRoot h hg
  have he := (hu _ hp).mpr rfl
  have hv := (fixed h hp).mp he
  have hs := h.K
  have pos := pathPos h hc recn
  rcases le_total (c 0) (root a b r s d) with g|g
  · have bd : ∀ n, c n ≤ root a b r s d := by
      intro n
      induction n with
      | zero => exact g
      | succ n ih => rw [recn]; exact (stepOrder h (pos n) ih).trans_eq he
    have mo : Monotone c := by
      apply monotone_nat_of_le_succ
      intro n
      rw [recn]
      rcases (bd n).eq_or_lt with e|lt
      · rw [e, he]
      have w := down h (pos n) lt
      rw [hv, div_lt_div_iff₀ hs (pos n)] at w
      unfold F
      linarith
    have ba : BddAbove (Set.range c) := ⟨_, Set.forall_mem_range.mpr bd⟩
    have ht := tendsto_atTop_ciSup mo ba
    have hl := hc.trans_le (le_ciSup ba 0)
    exact ⟨.inl mo, ba, ((hu _ hl).mp (limitFixed h recn hl ht)) ▸ ht⟩
  · have bd : ∀ n, root a b r s d ≤ c n := by
      intro n
      induction n with
      | zero => exact g
      | succ n ih => rw [recn]; exact he.symm.trans_le (stepOrder h hp ih)
    have mo : Antitone c := by
      apply antitone_nat_of_succ_le
      intro n
      rw [recn]
      rcases (bd n).eq_or_lt with e|lt
      · rw [← e, he]
      have w := down h hp lt
      rw [hv, div_lt_div_iff₀ (pos n) hs] at w
      unfold F
      linarith
    have ba : BddBelow (Set.range c) := ⟨_, Set.forall_mem_range.mpr bd⟩
    have ht := tendsto_atTop_ciInf mo ba
    have hl := hp.trans_le (le_ciInf bd)
    exact ⟨.inr mo, ⟨c 0, Set.forall_mem_range.mpr fun n => mo (Nat.zero_le n)⟩,
      ((hu _ hl).mp (limitFixed h recn hl ht)) ▸ ht⟩


omit hc recn in
theorem boundary :
    (0 < r → (a < (d/s)^r ↔ s*a^r⁻¹ < d)) ∧
    (r < 0 → (a < (d/s)^r ↔ d < s*a^r⁻¹)) := by
  have ha := h.A
  have hd := div_pos h.D h.K
  constructor
  · intro hr
    rw [mul_comm, ← lt_div_iff₀ h.K, ← rpow_lt_rpow_iff (by positivity) hd.le hr,
      rpow_inv_rpow ha.le h.R]
  · intro hr
    rw [mul_comm, ← div_lt_iff₀ h.K, ← rpow_lt_rpow_iff_of_neg (by positivity) hd hr,
      rpow_inv_rpow ha.le h.R]

omit hc recn in
theorem sides (hx : 0 < x) :
    (0 < r → (1+(s*a^r⁻¹-d))*x < F a b r s d x) ∧
    (r < 0 → F a b r s d x < (1+(s*a^r⁻¹-d))*x) := by
  have ha := h.A
  have hb := h.B
  have g : a < a+b/x^r := lt_add_of_pos_right _ (by positivity)
  unfold F
  constructor
  · intro hr
    have w := rpow_lt_rpow ha.le g (inv_pos.mpr hr)
    rw [← ratio ha hb hx h.R, lt_div_iff₀ hx] at w
    linarith [mul_lt_mul_of_pos_left w h.K]
  · intro hr
    have w := rpow_lt_rpow_of_neg ha g (inv_lt_zero.mpr hr)
    rw [← ratio ha hb hx h.R, div_lt_iff₀ hx] at w
    linarith [mul_lt_mul_of_pos_left w h.K]

theorem takeoff (hr : 0 < r) (hg : d ≤ s*a^r⁻¹) :
    (∀ u : ℝ, 0 < u → u < F a b r s d u) ∧
    (∀ n : ℕ, c 0 * (1+(s*a^r⁻¹-d))^n ≤ c n) ∧ Tendsto c atTop atTop := by
  have hs : 1 ≤ 1+(s*a^r⁻¹-d) := by linarith
  have g : ∀ u : ℝ, 0 < u → u < F a b r s d u := fun u hu =>
    (le_mul_of_one_le_left hu.le hs).trans_lt ((sides h hu).1 hr)
  have pos := pathPos h hc recn
  refine ⟨g, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, recn, mul_comm _ (1+_)]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans ((sides h (pos n)).1 hr).le
  · have mo : Monotone c := monotone_nat_of_le_succ fun n => by rw [recn]; exact (g _ (pos n)).le
    rcases tendsto_atTop_of_monotone mo with t|⟨u, t⟩
    · exact t
    have hu := hc.trans_le (ge_of_tendsto t (Eventually.of_forall fun n => mo (Nat.zero_le n)))
    exact False.elim ((g u hu).ne' (limitFixed h recn hu t))

theorem extinction (hr : r < 0) (hg : s*a^r⁻¹ ≤ d) :
    (∀ u : ℝ, 0 < u → F a b r s d u < u) ∧ Antitone c ∧ Tendsto c atTop (𝓝 0) := by
  have g : ∀ u : ℝ, 0 < u → F a b r s d u < u := fun u hu =>
    ((sides h hu).2 hr).trans_le (mul_le_of_le_one_left hu.le (by linarith))
  have pos := pathPos h hc recn
  have mo : Antitone c := antitone_nat_of_succ_le fun n => by rw [recn]; exact (g _ (pos n)).le
  have t := tendsto_atTop_ciInf mo ⟨0, Set.forall_mem_range.mpr fun n => (pos n).le⟩
  have hl : 0 ≤ ⨅ n, c n := le_ciInf fun n => (pos n).le
  rcases hl.eq_or_lt with e|lt
  · exact ⟨g, mo, e.symm ▸ t⟩
  exact False.elim ((g _ lt).ne (limitFixed h recn lt t))


theorem uniformTrap (hr : r < 0) (n : ℕ) :
    c n ≤ max (c 0) (s*b^r⁻¹/d) := by
  let M := max (c 0) (s*b^r⁻¹/d)
  have bound : s*b^r⁻¹ ≤ M*d := (div_le_iff₀ h.D).mp (le_max_right _ _)
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rw [recn]
    have j := mul_le_mul_of_nonneg_left ih (sub_pos.mpr h.U).le
    have g := mul_lt_mul_of_pos_left (ceiling h.A h.B hr (pathPos h hc recn n)) h.K
    unfold F
    change _ ≤ M
    change (1-d)*c n ≤ (1-d)*M at j
    linarith

theorem exponential (hr : 0 < r) (hg : d < s*a^r⁻¹) :
    (∀ n : ℕ, c 0 * (1+(s*a^r⁻¹-d))^n ≤ c n) ∧
    Tendsto (fun n : ℕ => c 0 * (1+(s*a^r⁻¹-d))^n) atTop atTop :=
  ⟨(takeoff h hc recn hr hg.le).2.1,
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1+(s*a^r⁻¹-d))).const_mul_atTop hc⟩

end
end AB

