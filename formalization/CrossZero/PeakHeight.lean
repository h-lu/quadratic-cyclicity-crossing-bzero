module

public import CrossZero.PeakField

@[expose] public section

/-! A single endpoint for both sides and the exact physical sign
test for regularity. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal
variable {a c : ℝ}

structure Cap (c a : ℝ) where
  E : Settings → ℝ
  smooth : ContDiffAt ℝ 16 E (ref a)
  atRef : E (ref a) = 1
  equilibrium : ∀ᶠ p in 𝓝 (ref a), rest c p (E p) = 0

theorem cap (c a : ℝ) : Nonempty (Cap c a) := by
  have hd : HasDerivAt (fun t => rest c (ref a) t) (-1) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).const_sub 1
  obtain ⟨E,he,hc,hr,_⟩ := Saddle.implicit_finite (n := 16) (by decide)
    (rest_c c (ref a) one_ne_zero) (by simp) hd (by norm_num)
  exact ⟨⟨E,hc,he,hr⟩⟩

namespace Cap
variable (e : Cap c a)

def rev : Cap c (-a) where
  E p := e.E p.flip
  smooth := by
    have h : ContDiffAt ℝ 16 e.E (ref (-a)).flip := by simpa using e.smooth
    exact h.comp (ref (-a)) (f := Settings.flip) Settings.flip_c.contDiffAt
  atRef := by simp [e.atRef]
  equilibrium := by
    have ht : Tendsto Settings.flip (𝓝 (ref (-a))) (𝓝 (ref a)) := by
      simpa using (Settings.flip_c (n := 1)).continuous.tendsto (ref (-a))
    simpa using ht.eventually e.equilibrium

def height (x : Family) := e.E x.1 - x.2
def H (x : Family) := slope c x.1 (e.E x.1) (e.height x)
def A (x : Family) := drag c x.1 (e.height x)
def C (x : Family) := bend c x.1 (e.height x)
def acc (p : Settings) (y v : ℝ) := y*e.H (p,y)+e.A (p,y)*v+e.C (p,y)*v^2

@[simp] lemma height_ref (y : ℝ) : e.height (ref a,y) = 1-y := by simp [height,e.atRef]
@[simp] lemma H_ref (y : ℝ) : e.H (ref a,y) = 1 := by simp [H]
@[simp] lemma A_ref (y : ℝ) : e.A (ref a,y) = a := by simp [A]
@[simp] lemma C_ref (y : ℝ) : e.C (ref a,y) = 0 := by simp [C]
@[simp] lemma height_rev (x : Family) : e.rev.height (swap x) = e.height x := by
  simp [rev,height,swap]
@[simp] lemma H_rev (x : Family) : e.rev.H (swap x) = e.H x := by
  simp [H,rev,height,swap]
@[simp] lemma A_rev (x : Family) : e.rev.A (swap x) = -e.A x := by
  simp [A,rev,height,swap]

lemma height_c : ContDiffAt ℝ 16 e.height (ref a,0) :=
  (e.smooth.comp _ (f := @Prod.fst Settings ℝ) contDiffAt_fst).sub contDiffAt_snd

set_option maxHeartbeats 600000 in
lemma smooth_all : ContDiffAt ℝ 16 e.H (ref a,0) ∧ ContDiffAt ℝ 16 e.A (ref a,0) ∧
    ContDiffAt ℝ 16 e.C (ref a,0) := by
  have he : ContDiffAt ℝ 16 (fun x : Family => e.E x.1) (ref a,0) :=
    e.smooth.comp _ (f := @Prod.fst Settings ℝ) contDiffAt_fst
  have hh := e.height_c
  unfold H A C slope drag bend n b d B Settings.m Settings.a Settings.k Settings.b Settings.g Settings.δ
  refine ⟨?_,?_,?_⟩ <;> fun_prop (disch := simp [e.atRef])

lemma laws : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < e.E x.1 ∧ (c*x.1.m)^2 < e.height x ∧
    0 < e.H x ∧ rest c x.1 (e.height x) = x.2*e.H x := by
  have he : Tendsto (fun x : Family => e.E x.1) (𝓝 (ref a,0)) (𝓝 1) := by
    rw [← e.atRef]
    exact e.smooth.continuousAt.comp (f := Prod.fst) continuousAt_fst
  have hh : ContinuousAt (fun x : Family => (c*x.1.m)^2) (ref a,0) := by unfold Settings.m;fun_prop
  have hl := (e.height_c.continuousAt.sub hh).eventually
    (lt_mem_nhds (show 0 < e.height (ref a,0)-(c*(ref a).m)^2 by rw [e.height_ref];simp [ref]))
  filter_upwards [he.eventually (lt_mem_nhds one_pos),hl,e.smooth_all.1.continuousAt.eventually
    (lt_mem_nhds (show 0 < e.H (ref a,0) by simp)),continuousAt_fst.eventually e.equilibrium]
    with x hp h₁ h₂ h₃
  have hy := sub_pos.mp h₁
  refine ⟨hp,hy,h₂,?_⟩
  rw [slope_eq hp ((sq_nonneg _).trans_lt hy),h₃,zero_add,H,
    show e.E x.1-e.height x = x.2 by unfold height;ring]

lemma regular (hc : 0 < c) : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m →
    ((x.1.actual c).regular (e.height x/(c*x.1.m)^2) ↔ 0 < x.2) := by
  filter_upwards [e.laws] with x h hm
  have hs := pow_pos (mul_pos hc hm) 2
  have ht := hs.trans h.2.1
  have he := (rest_actual hc hm ht).symm.trans h.2.2.2
  rw [Params.regular,and_iff_right (div_pos ht hs)]
  rw [← mul_pos_iff_of_pos_right h.2.2.1,← he,neg_mul,neg_pos]
  exact ⟨mul_neg_of_pos_of_neg (div_pos hs ht),fun h' => neg_of_mul_neg_right h' (div_pos hs ht).le⟩

end Cap
end CrossZero.UpperArc.Peak
