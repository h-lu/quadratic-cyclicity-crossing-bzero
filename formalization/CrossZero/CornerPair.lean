module

public import CrossZero.CornerFibreAxis

@[expose] public section

/-! One and the same pair of sections for the two ends of the
corner, and the exact range of the incoming coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}

structure Pair (W : Weight b (N+1)) (c v : ℝ) where
  r : Frame c
  e : End c
  d : Factor e r.g
  κ : ℝ
  a : ℝ
  scale : 0 < c
  hp : 0 < κ
  ready : ∀ᶠ p in 𝓝 origin, Ready r d κ a p
  f : Left.Profile r b κ v
  g : r.Landing d b κ v
  align : Left.Aligned r κ
  left : Station W c v 1 0
  right : Station W c v (-1) 0

theorem pairs {b : Chart (outer M) (8+1)} (W : Weight b (N+1))
    (hM : 1 ≤ M) (hl : ‖origin‖ < M) (hr : ‖rightP‖ < M) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (Pair W c v) := by
  filter_upwards [W.valid (Nat.succ_pos _) hM hl,W.valid (Nat.succ_pos _) hM hr,
    Left.at_edge b hM hl,Section.at_line_end b hM hr one_pos,self_mem_nhdsWithin]
    with c hL hR he hf hc
  obtain ⟨r⟩ := frame c
  obtain ⟨e⟩ := endpoint c
  obtain ⟨d⟩ := factor e r.g
  obtain ⟨κ,hκ,hg,hs,ha,ht⟩ := (eventually_mem_nhdsWithin.and ((good r e d).and
    ((Left.starts r).and ((Left.alignments r).and (r.outgoing d))))).exists
  obtain ⟨a,hh⟩ := (ready hc r e d hκ hg).exists
  obtain ⟨l,ln,l₀,lp,lv⟩ := hL
  obtain ⟨q,qn,q₀,qp,qv⟩ := hR
  filter_upwards [Left.cuts r κ he,ht.landings le_rfl hc hf,Ioo_mem_nhdsGT lp,Ioo_mem_nhdsGT qp]
    with v hu hv hl hr
  obtain ⟨f⟩ := hu.choose_spec.profile hs hc
  exact ⟨⟨r,e,d,κ,a,hc,hκ,hh,f,hv.some,ha,
    ⟨l,ln,l₀,Ioo_subset_Ioc_self hl,lv⟩,⟨q,qn,q₀,Ioo_subset_Ioc_self hr,qv⟩⟩⟩

namespace Pair
variable (h : Pair W c v)

def Q := h.r.level h.d h.κ h.a
def live (x : Family) := 0 < x.1.m ∧ h.e.edge x.1 < x.2
def launch (x : Family) : Family := (x.1,h.d.E x)
def L (x : Family) := x.2*h.f.U x
def R (x : Family) := h.g.R (h.launch x)

@[simp] lemma launch0 : h.launch tip = tip := Prod.ext rfl h.d.E0
@[simp] lemma L0 (p : Settings) : h.L (p,0) = 0 := zero_mul _
@[simp] lemma R0 : h.R tip = 1 := by rw [R,h.launch0,h.g.value]
lemma launch_c : ContDiff ℝ 16 h.launch := contDiff_fst.prodMk h.d.smooth
lemma launch_t : Tendsto h.launch (𝓝 tip) (𝓝 tip) := by
  simpa only [h.launch0] using h.launch_c.continuous.tendsto tip
lemma L_c : ContDiffAt ℝ 10 h.L tip := contDiffAt_snd.mul h.f.smooth
lemma R_c : ContDiffAt ℝ 10 h.R tip := by
  have hs := h.g.smooth
  rw [← h.launch0] at hs
  exact hs.comp _ (f := h.launch) ((h.launch_c.of_le (by norm_num)).contDiffAt)
lemma live_pos (hx : h.live x) : 0 < x.2 := (le_max_left ..).trans_lt hx.2
lemma live_near : ∀ᶠ x in 𝓝 tip, h.live x → ∀ᶠ y in 𝓝 x, h.live y := by
  filter_upwards [continuousAt_fst.eventually (h.e.smooth.eventually (by simp))] with x hx hm
  exact (continuousAt_fst.fst.fst.eventually (lt_mem_nhds hm.1)).and
    (((continuousAt_const.max hx.continuousAt).comp (f := Prod.fst)
      continuousAt_fst).eventually_lt continuousAt_snd hm.2)

lemma feasible : ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 → h.r.Live h.d h.κ h.a x := by
  have hr := h.ready.self_of_nhds
  have hp := (hr.bounds (right_mem_Ioc.mpr hr.left)).1
  have hi : h.κ*h.d.E tip < h.r.tag h.d (origin,h.a) := by simpa only [h.d.E0,mul_zero] using hp
  have ht : ContinuousAt (fun x : Family => h.r.tag h.d (x.1,h.a)) tip :=
    (h.r.tag_c h.d).continuous.continuousAt.comp (f := fun x : Family => (x.1,h.a))
      (continuousAt_fst.prodMk continuousAt_const)
  filter_upwards [continuousAt_snd.eventually (gt_mem_nhds h.hp),
    (continuousAt_const.mul
      h.d.smooth.continuous.continuousAt).eventually_lt ht hi] with x hs he hx
  exact ⟨⟨hx,hs⟩,he⟩

end Pair
end CrossZero.UpperArc.Corner
