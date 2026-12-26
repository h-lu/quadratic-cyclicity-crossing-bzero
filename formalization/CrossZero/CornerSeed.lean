module

public import CrossZero.CornerLeftFlight

@[expose] public section

/-! Smooth launch at the true incoming section, including the
zero-height-ratio face. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)}
  {M : ℝ}

namespace Left
variable {q s₀ v₀ : ℝ} {y₀ : Trial}

variable {l τ β b₀ m : ℝ}

def site (κ : ℝ) (x : Family) : Bundle := (x.1,x.2,-κ)
def seed (r : Frame c) (κ : ℝ) (x : Family) : Plane :=
  (Real.exp (-(r.f.b (r.back (site κ x))).1),(r.back (site κ x)).2.2)

structure Start (r : Frame c) (κ : ℝ) : Prop where
  pos : 0 < (seed r κ tip).1
  neg : (seed r κ tip).2 < 0
  smooth : ContDiffAt ℝ 16 (seed r κ) tip
  start : ∀ᶠ x in 𝓝 tip, scale x (seed r κ x) = (r.back (site κ x)).2

theorem starts (r : Frame c) : ∀ᶠ κ in 𝓝[>] (0:ℝ), Start r κ := by
  have ht : Tendsto (fun κ => site κ tip) (𝓝[>] (0:ℝ)) (𝓝 zeroX) := by
    simpa [site,tip] using
      (show ContinuousAt (fun κ => site κ tip) 0 by unfold site;fun_prop).continuousWithinAt
        (s := Ioi 0) |>.tendsto
  filter_upwards [ht.eventually (r.back_c.eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr r.factors),self_mem_nhdsWithin]
    with κ hc h hκ
  have hs : ContDiffAt ℝ 17 (site κ) tip := by unfold site;fun_prop
  have hh := hc.comp tip (f := site κ) hs
  have he := h.self_of_nhds
  have hz : (r.back (site κ tip)).2.1 = 0 := he.2.1.trans (zero_mul _)
  refine ⟨Real.exp_pos _,?_,?_,?_⟩
  · change (r.back (site κ tip)).2.2 < 0
    rw [he.2.2,hz,show r.g.curve ((site κ tip).1,0) = 0 from r.g.curve_tip,zero_add]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hκ) (Real.exp_pos _)
  · exact (((r.f.smooth.contDiffAt.comp tip (f := fun x => r.back (site κ x)) hh).fst.neg.exp).prodMk
      hh.snd.snd).of_le (by norm_num)
  filter_upwards [hs.continuousAt.eventually h] with x hx
  exact Prod.ext hx.2.1.symm rfl

def run (r : Frame c) (κ u : ℝ) := 1/u+(seed r κ tip).2
def launch (r : Frame c) (κ : ℝ) (y : Trial) : Local :=
  ((y.1,run r κ y.2),seed r κ y.1)
def stop (r : Frame c) (κ : ℝ) (y : Trial) :=
  endMap (flow c) (domain c) (launch r κ y)
def finish (r : Frame c) (κ : ℝ) (y : Trial) := Left.pos c y.1 (stop r κ y)

namespace Start
variable (h : Start r κ)
include h

omit h in
lemma run_pos (r : Frame c) (κ : ℝ) : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < run r κ u := by
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (-(seed r κ tip).2))]
    with u hu
  rw [run,one_div]
  linarith

lemma launch_c (hu : 0 < u) : ContDiffAt ℝ 16 (launch r κ) (tip,u) :=
  (contDiffAt_fst.prodMk ((contDiffAt_const.div contDiffAt_snd hu.ne').add
    contDiffAt_const)).prodMk (h.smooth.comp (tip,u) (f := Prod.fst) contDiffAt_fst)

lemma stop_c (hu : 0 < u) (hq : 0 < run r κ u) :
    ContDiffAt ℝ 16 (stop r κ) (tip,u) :=
  ((reference c h.pos h.neg hq).local (n := 15) (domain_open c) (flow_c c)).1.comp
    _ (f := launch r κ) (h.launch_c hu)

lemma stop_ref (hq : 0 < run r κ u) :
    0 < (stop r κ (tip,u)).1 ∧ (stop r κ (tip,u)).2 = -1/u := by
  have hr := reference c h.pos h.neg hq
  have hi := hr.end_eq (flow_c (j := 1) c)
  change stop r κ (tip,u) = _ at hi
  refine ⟨by rw [hi];exact (hr.mem 1 (by simp)).1,?_⟩
  rw [hi,path,run];dsimp only;ring

lemma flight (hu : 0 < u) (hq : 0 < run r κ u) (hc : 0 < c) :
    ∀ᶠ y : Trial in 𝓝 (tip,u), 0 < y.1.1.m → 0 < y.1.2 →
    Above (y.1.1.actual c).field (r.entry κ y.1) (original (c*y.1.1.m) (finish r κ y)) ∧
      ∀ τ β l : ℝ, Triangle c y.1.1 τ β l →
        barrier τ l (point c y.1.1 (r.back (site κ y.1)).2) = 0 →
        barrier τ l (finish r κ y) = 0 := by
  have hv := ((reference c h.pos h.neg hq).local (n := 15) (domain_open c) (flow_c c)).2
  have ht := (h.launch_c hu).continuousAt
  filter_upwards [ht.eventually hv,ht.fst.snd.eventually (lt_mem_nhds hq),
    continuousAt_fst.eventually h.start] with y hy hp he hm hw
  obtain ⟨γ,hγ,hh⟩ := hy
  change stop r κ y = γ 1 at hh
  have hi : Left.pos c y.1 (launch r κ y).2 = point c y.1.1 (r.back (site κ y.1)).2 := by
    exact congrArg (point c y.1.1) he
  have hf := arc hγ hc hm hw hp
  change Above _ (original _ (Left.pos c y.1 (launch r κ y).2)) _ at hf
  rw [hi] at hf
  unfold finish
  rw [hh]
  exact ⟨hf,fun _ _ _ ho hb => on_line hγ hw ho (hi.symm ▸ hb)⟩

end Start
end Left
end CrossZero.UpperArc.Corner
