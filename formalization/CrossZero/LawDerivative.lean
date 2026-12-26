module

public import CrossZero.ReflectFlight

@[expose] public section

/-! A smooth continuation of the small tail, and the exact logarithmic
derivative formula on the physical side of each separatrix. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.Saddle.Law
open Power.Negative

variable {d : ℝ} (l : Law d)

def gap (z : Params × ℝ) := l.E z.1-z.2
def tail (z : Params × ℝ) := (max (l.gap z) 0)^(l.expo z.1) * l.C z
def floor (z : Params × ℝ) := l.B z.1 + l.tail z
def unit (z : Params × ℝ) := l.expo z.1*l.C z-l.gap z*lastD l.C z
def J (z : Params × ℝ) := log (l.unit z)
def expM (p : Params) := l.expo p - 1
def logSlope (p : Params) (Q : ℝ) := l.expM p * log (l.E p-Q) + l.J (p,Q)

lemma gap0 : l.gap (tip d) = 0 := sub_eq_zero.mpr l.E0
lemma g_pos : 0 < l.expM (ref d) := by unfold expM; linarith [l.expo_large]
lemma gC : ContDiffAt ℝ 4 l.expM (ref d) :=
  (l.expoC.of_le (by norm_num : (4:ℕ∞ω) ≤ 11)).sub contDiffAt_const
lemma gapC : ContDiffAt ℝ 4 l.gap (tip d) :=
  (ContDiffAt.comp (g := l.E) (f := @Prod.fst Params ℝ) (tip d)
    (l.Ec.of_le (by norm_num : (4:ℕ∞ω) ≤ 10)) contDiffAt_fst).sub contDiffAt_snd
lemma nC : ContDiffAt ℝ 4 (fun z : Params × ℝ => l.expo z.1) (tip d) :=
  ContDiffAt.comp (g := l.expo) (f := @Prod.fst Params ℝ) (tip d)
    (l.expoC.of_le (by norm_num)) contDiffAt_fst

lemma pwr {k : ℝ} (h : k ≤ 2) :
    ContDiffAt ℝ 4 (fun z => (max (l.gap z) 0)^(l.expo z.1-k)) (tip d) := by
  have hk : ((4:ℕ):ℝ) < l.expo (tip d).1 - k := by
    simp only [tip]; norm_num; linarith [l.expo_large]
  exact (high_power 4 (x := (l.gap (tip d),l.expo (tip d).1-k)) hk).comp (tip d)
    (f := fun z => (l.gap z,l.expo z.1-k)) (l.gapC.prodMk (l.nC.sub contDiffAt_const))

lemma tailC : ContDiffAt ℝ 4 l.tail (tip d) := by
  have h := l.pwr (by norm_num : (0:ℝ) ≤ 2)
  simp only [sub_zero] at h
  exact h.mul l.Cc

lemma tail_flat : HasFDerivAt (𝕜 := ℝ) l.tail 0 (tip d) := by
  let b := fun z : Params × ℝ => (max (l.gap z) 0)^(l.expo z.1-1)*l.C z
  have hb : ContinuousAt b (tip d) := ((l.pwr one_le_two).mul l.Cc).continuousAt
  have he : b (tip d) = 0 := by
    unfold b
    rw [l.gap0,max_self,Real.zero_rpow (show l.expo (tip d).1 - 1 ≠ 0 from l.g_pos.ne'),zero_mul]
  have ht : Tendsto b (𝓝 (tip d)) (𝓝 0) := by rw [← he]; exact hb
  apply (flat_product (l.gapC.differentiableAt (by norm_num)) l.gap0 ht).congr_of_eventuallyEq
  have hn : 1 < l.expo (tip d).1 := sub_pos.mp l.g_pos
  filter_upwards [l.nC.continuousAt.eventually (lt_mem_nhds hn)] with z hz
  change (max (l.gap z) 0)^(l.expo z.1) * l.C z = l.gap z * b z
  unfold b
  rcases le_or_gt (l.gap z) 0 with h|h
  · rw [max_eq_right h,Real.zero_rpow (show l.expo z.1 ≠ 0 by linarith),
      Real.zero_rpow (sub_pos.mpr hz).ne']
    ring
  rw [max_eq_left h.le,Real.rpow_sub_one h.ne']
  field_simp

lemma floorC : ContDiffAt ℝ 4 l.floor (tip d) :=
  (ContDiffAt.comp (g := l.B) (f := @Prod.fst Params ℝ) (tip d)
    (l.Bc.of_le (by norm_num : (4:ℕ∞ω) ≤ 10)) contDiffAt_fst).add l.tailC

lemma unitC : ContDiffAt ℝ 3 l.unit (tip d) :=
  ((l.nC.mul l.Cc).of_le (by norm_num : (3:ℕ∞ω) ≤ 4)).sub
    ((l.gapC.of_le (by norm_num : (3:ℕ∞ω) ≤ 4)).mul (lastD_smooth (n := 3) l.Cc))

lemma unit_pos : 0 < l.unit (tip d) := by
  rw [unit,l.gap0,zero_mul,sub_zero]
  exact mul_pos (show 0 < l.expo (ref d) by linarith [l.expo_large]) l.C0

lemma JC : ContDiffAt ℝ 3 l.J (tip d) := l.unitC.log l.unit_pos.ne'

lemma eq_floor : ∀ᶠ z in 𝓝 (tip d), z.2 < l.E z.1 → z.1.FL z.2 = l.floor z := by
  filter_upwards [l.shot] with z hz h
  rw [hz h,floor,tail,gap,max_eq_left (sub_nonneg.mpr h.le)]

lemma log_deriv : ∀ᶠ z in 𝓝 (tip d), z.2 < l.E z.1 →
    0 < -deriv z.1.FL z.2 ∧ log (-deriv z.1.FL z.2) = l.logSlope z.1 z.2 := by
  filter_upwards [l.unitC.continuousAt.eventually (lt_mem_nhds l.unit_pos),
    l.Cc.eventually (by norm_num), eventually_eventually_nhds.mpr l.shot] with z hu hc hh hz
  have ht : ContinuousAt (fun t => (z.1,t)) z.2 := by fun_prop
  have he : z.1.FL =ᶠ[𝓝 z.2] (fun t => l.B z.1+(l.E z.1-t)^(l.expo z.1)*l.C (z.1,t)) := by
    filter_upwards [ht.eventually hh,gt_mem_nhds hz] with t he hl
    exact he hl
  have hp := sub_pos.mpr hz
  have h1 := ((hasDerivAt_id' z.2).const_sub (l.E z.1)).rpow_const
    (p := l.expo z.1) (Or.inl hp.ne')
  have h2 : HasDerivAt (fun t => l.C (z.1,t)) (lastD l.C z) z.2 :=
    partial_last (n := 4) (by decide) hc
  have hd := (((h1.mul h2).const_add (l.B z.1)).congr_of_eventuallyEq he).deriv
  have he' : -deriv z.1.FL z.2 = (l.E z.1-z.2)^(l.expM z.1) * l.unit z := by
    rw [hd,expM,unit,gap,Real.rpow_sub_one hp.ne']
    field_simp
    ring
  rw [he']
  have hpos := Real.rpow_pos_of_pos hp (l.expM z.1)
  exact ⟨mul_pos hpos hu,by rw [log_mul hpos.ne' hu.ne',Real.log_rpow hp]; rfl⟩

def admissible (p : Params) (Q : ℝ) := Q < l.E p ∧ Q < l.E (rev p)

lemma admissible_closes : ∀ᶠ z in 𝓝 (tip d), Closes z.1 z.2 → l.admissible z.1 z.2 := by
  filter_upwards [l.domain,(rev_tip d).eventually l.domain] with z h h' hz
  exact ⟨h hz,h' hz.rev⟩

lemma f_eq : ∀ᶠ z in 𝓝 (tip d), Closes z.1 z.2 →
    z.1.f z.2 = l.floor z - l.floor (rev z.1,z.2) := by
  filter_upwards [l.admissible_closes,l.eq_floor,(rev_tip d).eventually l.eq_floor] with z ha h h' hz
  exact congrArg₂ (· - ·) (h (ha hz).1) (by rw [FR_eq]; exact h' (ha hz).2)

lemma D_eq : ∀ᶠ z in 𝓝 (tip d), l.admissible z.1 z.2 →
    z.1.D 1 z.2 = l.logSlope z.1 z.2 - l.logSlope (rev z.1) z.2 := by
  filter_upwards [l.log_deriv,(rev_tip d).eventually l.log_deriv] with ⟨p,Q⟩ h h' ha
  obtain ⟨h1,h2⟩ := h ha.1
  obtain ⟨h3,h4⟩ := h' ha.2
  dsimp only at *
  rw [Params.D,FR_eq,one_mul,← h2,← h4,← Real.log_div h1.ne' h3.ne',neg_div_neg_eq]

lemma logSlope_deriv : ∀ᶠ z in 𝓝 (tip d), z.2 < l.E z.1 →
    HasDerivAt (l.logSlope z.1) (-l.expM z.1 / l.gap z + lastD l.J z) z.2 := by
  filter_upwards [l.JC.eventually (by norm_num)] with z h hz
  have h1 := ((hasDerivAt_id' z.2).const_sub (l.E z.1)).log (sub_pos.mpr hz).ne'
  exact ((h1.const_mul (l.expM z.1)).add (partial_last (n := 3) (by decide) h)).congr_deriv
    (by unfold gap lastD; ring)

lemma D_deriv : ∀ᶠ z in 𝓝 (tip d), l.admissible z.1 z.2 →
    HasDerivAt (z.1.D 1) (l.expM (rev z.1) / l.gap (rev z.1,z.2) - l.expM z.1 / l.gap z +
      (lastD l.J z - lastD l.J (rev z.1,z.2))) z.2 := by
  filter_upwards [eventually_eventually_nhds.mpr l.D_eq,l.logSlope_deriv,
    (rev_tip d).eventually l.logSlope_deriv] with z he h h' ha
  have ht : ContinuousAt (fun t => (z.1,t)) z.2 := by fun_prop
  apply (((h ha.1).sub (h' ha.2)).congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [ht.eventually he,gt_mem_nhds ha.1,gt_mem_nhds ha.2] with t h0 h1 h2
  exact h0 ⟨h1,h2⟩

end CrossZero.Saddle.Law
