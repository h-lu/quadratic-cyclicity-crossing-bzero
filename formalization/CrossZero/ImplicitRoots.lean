module

public import CrossZero.LocalPrimitive

@[expose] public section

/-! One-dimensional transversality for a moving family. A sign
change supplies a root on the boundary of the zero set, even with
arbitrary other zero intervals present. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.ImplicitRoots

abbrev Family := ℝ × ℝ → ℝ
def dx (F : Family) (v : ℝ × ℝ) := fderiv ℝ F v (1,0)
def dy (F : Family) (v : ℝ × ℝ) := fderiv ℝ F v (0,1)
def Smooth (F : Family) (v : ℝ × ℝ) := ContDiffAt ℝ (⊤ : ℕ∞) F v

variable {F : Family} {x y l r : ℝ} {τ : ℝ → ℝ}

lemma Smooth.xderiv (h : Smooth F (x,y)) :
    HasDerivAt (fun t => F (t,y)) (dx F (x,y)) x :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ y))

lemma Smooth.yderiv (h : Smooth F (x,y)) :
    HasDerivAt (fun t => F (x,t)) (dy F (x,y)) y :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' y))

lemma Smooth.dx_cont {v : ℝ × ℝ} (h : Smooth F v) : ContinuousAt (dx F) v :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

lemma Smooth.dy_cont {v : ℝ × ℝ} (h : Smooth F v) : ContinuousAt (dy F) v :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

lemma graph_derivative (hf : Smooth F (x,τ x)) (hd : DifferentiableAt ℝ τ x)
    (he : ∀ᶠ u in 𝓝 x, F (u,τ u) = 0) :
    dx F (x,τ x) + deriv τ x * dy F (x,τ x) = 0 := by
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk hd.hasDerivAt)
  have hh : (fun t => F (t,τ t)) =ᶠ[𝓝 x] (fun _ => 0) := he
  have he' := h.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hh)
  unfold dx dy
  rw [show ((1,deriv τ x) : ℝ × ℝ) = (1,0) + deriv τ x • ((0,1):ℝ × ℝ) by
    ext <;> simp,map_add,map_smul,smul_eq_mul] at he'
  exact he'

lemma graph_constant (hτ : ContDiffAt ℝ (⊤ : ℕ∞) τ x)
    (hs : ∀ᶠ u in 𝓝 x, Smooth F (u,τ u) ∧ dy F (u,τ u) ≠ 0 ∧ dx F (u,τ u) = 0)
    (he : ∀ᶠ u in 𝓝 x, F (u,τ u) = 0) : ∀ᶠ u in 𝓝 x, τ u = τ x := by
  refine eq_of_common_derivative (f := τ) (g := fun _ => τ x) rfl ?_
  have h₁ : ContDiffAt ℝ 1 τ x := hτ.of_le (by simp)
  filter_upwards [hs,h₁.eventually (by simp),eventually_eventually_nhds.mpr he] with u hu ht hu'
  have hd := ht.differentiableAt (by simp)
  have h := graph_derivative hu.1 hd hu'
  rw [hu.2.2,zero_add,mul_eq_zero,or_iff_left hu.2.1] at h
  exact ⟨0,hd.hasDerivAt.congr_deriv h,hasDerivAt_const _ _⟩

def Simple (F : Family) (l r y : ℝ) : Prop :=
  ∃ t ∈ Ioo l r, F (t,y) = 0 ∧ dx F (t,y) ≠ 0

lemma Simple.persists (h : Simple F l r y) (hs : ∀ t ∈ Icc l r, Smooth F (t,y)) :
    ∀ᶠ z in 𝓝 y, Simple F l r z := by
  obtain ⟨t,ht,he,hd⟩ := h
  have hc := hs t (Ioo_subset_Icc_self ht)
  have hc' : Smooth (F ∘ Prod.swap) (y,t) :=
    ContDiffAt.comp (f := Prod.swap) (y,t) hc (contDiffAt_snd.prodMk contDiffAt_fst)
  obtain ⟨τ,hτ,hcτ,heτ,_⟩ := implicit_time hc' he hc.xderiv hd
  have ht' : Tendsto τ (𝓝 y) (𝓝 t) := by rw [← hτ]; exact hcτ.continuousAt
  filter_upwards [heτ,ht'.eventually (Ioo_mem_nhds ht.1 ht.2),
    (ht'.prodMk_nhds tendsto_id).eventually (hc.dx_cont.eventually_ne hd)] with z hz hm hn
  exact ⟨τ z,hm,hz,hn⟩

end CrossZero.ImplicitRoots
