module

public import CrossZero.CornerFibreLine

@[expose] public section

/-! Exact value of the left label at the moving saddle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (8+1)}
  {M : ℝ}

namespace Left
variable {q s₀ v₀ : ℝ} {y₀ : Trial}

variable {l τ β b₀ m : ℝ}


lemma saddle_line (ho : Triangle c p τ β l) (ht : τ < 0) (hk : 0 < κ)
    (hd : 0 < r.g.decay (p,-τ))
    (h0 : r.back (p,-τ,0) = (p,-τ,r.g.curve (p,-τ)))
    (hh : ∀ s ∈ Icc 0 κ, Covers r ((p,τ,β,l),s)) :
    barrier τ l (point c p (r.back (site κ (p,-τ))).2) = 0 := by
  have hj (s) (hs : s ∈ Icc 0 κ) := along_jet ho (hh s hs).2.1 (hh s hs).1
  have he : along r p τ l κ = 0 := by
    apply forced_zero hd hk _ (fun s hs => (hj s hs).diff)
    · intro s hs
      have h := hj s (Ioo_subset_Icc_self hs)
      refine ⟨_,(hh s (Ioo_subset_Icc_self hs)).2.2.2,?_⟩
      have he := h.eq
      rw [show -r.g.decay (p,-τ)*s = (-r.g.decay (p,-τ)*s) • (1:ℝ) by simp,
        map_smul,smul_eq_mul,mul_comm] at he
      exact he
    simp [along,site,h0,defect,root_curve r.g ho]
  have hp : 0 < (r.back (site κ (p,-τ))).2.1 :=
    (hh κ (right_mem_Icc.mpr hk.le)).2.2.1.trans_gt
      (mul_pos (neg_pos.mpr ht) (Real.exp_pos _))
  simp only [point,barrier,Peak.d,ho.drift,mul_zero,zero_mul,_root_.sub_zero]
  simp only [along,defect] at he
  field_simp
  linarith

def Aligned (r : Frame c) (κ : ℝ) := ∀ᶠ x in 𝓝 root,
  Triangle.On c x.1 x.2 → x.2.1 < 0 →
    barrier x.2.1 x.2.2.2 (point c x.1 (r.back (site κ (x.1,-x.2.1))).2) = 0

lemma alignments (r : Frame c) : ∀ᶠ κ in 𝓝[>] (0:ℝ), Aligned r κ := by
  have hy : Tendsto (fun x : Triangle.Info => (x.1,-x.2.1)) (𝓝 root) (𝓝 tip) := by
    simpa [root,Triangle.start,tip,origin] using
      (show Continuous (fun x : Triangle.Info => (x.1,-x.2.1)) by fun_prop).tendsto root
  have hd := r.g.decay_c.continuous.continuousAt.eventually
    (lt_mem_nhds (r.g.decay_tip.trans_gt zero_lt_one))
  have ht : Tendsto (fun t : ℝ => (root,t)) (𝓝[>] 0) (𝓝 (root,0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (near_radial (covers r))),
    self_mem_nhdsWithin] with κ hh hk
  have hu : Tendsto (fun x => (x,κ)) (𝓝 root) (𝓝 (root,κ)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hy.eventually r.axis,hy.eventually hd,hu.eventually hh] with x h₀ hp hv ho ht
  exact saddle_line ho ht hk hp h₀ hv

lemma Profile.identity (f : Profile r b κ v) (h : Aligned r κ) :
    ∀ᶠ x in 𝓝 root, Triangle.On c x.1 x.2 → x.2.1 < 0 → -x.2.1*f.U (x.1,-x.2.1) = x.2.2.2 := by
  have hy : Tendsto (fun x : Triangle.Info => (x.1,-x.2.1)) (𝓝 root) (𝓝 tip) := by
    simpa [root,Triangle.start,tip,origin] using
      (show Continuous (fun x : Triangle.Info => (x.1,-x.2.1)) by fun_prop).tendsto root
  have hb : ∀ᶠ x in 𝓝 root, x.2.2.1 < 0 :=
    continuousAt_snd.snd.fst.eventually (gt_mem_nhds (show root.2.2.1 < 0 by norm_num [root,Triangle.start]))
  filter_upwards [hy.eventually f.flight,h,hb] with x hf hh hn ho ht
  exact (hf (Triangle.scale ho) (neg_pos.mpr ht)).2 _ _ _ ho hn ht.le (hh ho ht)

end Left
end CrossZero.UpperArc.Corner
