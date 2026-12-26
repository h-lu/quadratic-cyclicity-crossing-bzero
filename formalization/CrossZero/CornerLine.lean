module

public import CrossZero.CornerInvariant

@[expose] public section

/-! A radial rigidity argument at the signed endpoint. It works
when the lower endpoint is zero or a positive moving equilibrium. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {l τ β : ℝ}
namespace Graph
variable (g : Graph c)

lemma rigid (h : Triangle c p τ β l) (ha : a ≤ κ) (hz : a*g.curve (p.flip,a) = 0)
    (hv : ∀ t ∈ Ioc a κ, 0 < t*g.curve (p.flip,t))
    (hh : ∀ t ∈ Icc a κ, g.cof p τ l t < 0 ∧
      t*g.curve (p.flip,t)*lastD g.curve (p.flip,t) = G c (p.flip,t) (g.curve (p.flip,t))) :
    g.offset p τ l κ = 0 := by
  have h₀ : g.offset p τ l a = 0 := by
    have hi := hh a (left_mem_Icc.mpr ha)
    have he := g.equation h hi.2
    rw [hz,zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hi.1.ne
  let F (t : ℝ) := g.offset p τ l (a+t)
  have hd (t : ℝ) : HasDerivAt F (lastD g.curve (p.flip,a+t)-1/l) t := by
    simpa only [mul_one] using! (g.offset_d p τ l (a+t)).comp t ((hasDerivAt_id' t).const_add a)
  have he : F (κ-a) = 0 := by
    apply radial_rigidity (sub_nonneg.mpr ha) (by simp [F,h₀])
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : a+t ∈ Ioc a κ := ⟨lt_add_of_pos_right _ ht.1,by linarith [ht.2]⟩
    obtain ⟨hc,hs⟩ := hh _ (Ioc_subset_Icc_self ht')
    refine ⟨_,hd t,nonpos_of_mul_nonpos_right ?_ (hv _ ht')⟩
    rw [← mul_assoc,g.equation h hs]
    exact (mul_assoc _ _ _).trans_le (mul_nonpos_of_nonpos_of_nonneg hc.le (mul_self_nonneg _))
  simpa [F] using he

def Fits (x : Triangle.Info × ℝ) :=
  let t := x.2
  let p := x.1.1.flip
  g.cof x.1.1 x.1.2.1 x.1.2.2.2 t < 0 ∧
    t*g.curve (p,t)*lastD g.curve (p,t) = G c (p,t) (g.curve (p,t))

lemma uniform (e : End c) : ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝 start,
    Triangle.On c x.1 x.2 → g.offset x.1 x.2.1 x.2.2.2 κ = 0 := by
  have ht : Tendsto (fun x : Triangle.Info × ℝ => (x.1.1.flip,x.2))
      (𝓝 (start,0)) (𝓝 tip) :=
    (flip_t.comp (show Tendsto (fun x : Triangle.Info × ℝ => x.1.1)
      (𝓝 (start,0)) (𝓝 rightP) from continuousAt_fst.fst)).prodMk_nhds continuousAt_snd
  have hl : ∀ᶠ x in 𝓝 (start,0), g.Fits x ∧
      (e.edge x.1.1.flip < x.2 → 0 < x.2*g.curve (x.1.1.flip,x.2)) := by
    filter_upwards [g.cof_neg,ht.eventually g.tangent,ht.eventually (e.positive g)]
      with x h₁ h₂ h₃
    refine ⟨⟨h₁,h₂⟩,fun he => ?_⟩
    obtain ⟨ht,hh⟩ := h₃.2.2.2.mp he
    exact mul_pos ht (mul_pos hh (g.pos _))
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp hl
  have hp : Tendsto (fun x : Triangle.Info => x.1.flip) (𝓝 start) (𝓝 origin) :=
    flip_t.comp (show Tendsto (Prod.fst : Triangle.Info → Settings)
      (𝓝 start) (𝓝 rightP) from continuousAt_fst)
  filter_upwards [Ioo_mem_nhdsGT hε] with κ hκ
  filter_upwards [hp.eventually e.factor,(e.edge_near.comp hp).eventually (gt_mem_nhds hκ.1),
    Metric.ball_mem_nhds start hε] with x he ha hx h
  let b := e.edge x.1.flip
  have hz : b*g.curve (x.1.flip,b) = 0 := by
    rw [curve,he]
    unfold b End.edge
    rcases le_total 0 (e.τ x.1.flip) with h'|h'
    · simp [max_eq_right h']
    simp [max_eq_left h']
  have hi (t) (ht : t ∈ Icc b κ) : dist (x,t) (start,0) < ε := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hx,by rw [Real.dist_eq,_root_.sub_zero,abs_of_nonneg
      ((le_max_left ..).trans ht.1)];exact ht.2.trans_lt hκ.2⟩
  exact g.rigid h ha.le hz (fun _ ht => (hh (hi _ (Ioc_subset_Icc_self ht))).2 ht.1)
    (fun _ ht => (hh (hi _ ht)).1)

end Graph
end CrossZero.UpperArc.Corner
