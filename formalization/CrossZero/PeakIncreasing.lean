module

public import CrossZero.PeakShape

@[expose] public section

/-! The increasing test controls the entire inner interval for
a fixed field in the branch with comparable asymmetry. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}


namespace Ratios
variable (s : Ratios F Z ρ p j r)
include s

lemma powers_positive (f : Shot w c v p.a J) (g : Shot w c v (-p.a) J) :
    (∃ P > 0, Tendsto (fun i => exponent g (revZ (Z i))) F (𝓝 P)) ∧
      ∃ Q > 0, Tendsto (fun i => exponent f (Z i)) F (𝓝 Q) := by
  have h₁ : Tendsto (fun i => (zoom (revZ (Z i))).1) F (𝓝 (ref (-p.a))) := by
    have he := (Settings.flip_c (n := 1)).continuous.continuousAt.tendsto.comp s.point_limit
    rw [flip_ref] at he
    simpa only [revZ_zoom,swap,Function.comp_def] using he
  exact ⟨⟨_,g.u.expo0.trans_gt (add_pos one_pos (div_pos (pos_pos _) (pos_pos _))),
    g.u.expo_c.continuousAt.tendsto.comp h₁⟩,
    ⟨_,f.u.expo0.trans_gt (add_pos one_pos (div_pos (pos_pos _) (pos_pos _))),
    f.u.expo_c.continuousAt.tendsto.comp s.point_limit⟩⟩

lemma shifted (g : Shot w c v (-p.a) J) {U V : ι → ℝ → ℝ} {l m : ℝ}
    (hu : Lift F 2 U l) (hv : Lift F 2 V m) (hp : 0 < 1+r*l) :
    ∀ᶠ y in Inside F, 0 < 1+ρ y.1*U y.1 y.2 -
      scaleD c (Z y.1)*ρ y.1*g.shift (revZ (sampled Z y))*V y.1 y.2 := by
  have he := (Shot.shift_c (p := p.flip) (by simp [s.drift]) s.force g).comp
    ((0:ℝ),p,(0:ℝ)) (f := revZ) revZ_c.contDiffAt
  have hs := lift_time (z := (0,p,0)) (P := g.shift ∘ revZ) s.lim (he.of_le (by norm_num))
  have hd : Tendsto (fun i => scaleD c (Z i)) F (𝓝 0) := by
    simpa [Function.comp_def,scaleD] using
      ((scaleD_c (s := 1) c).continuous.tendsto _).comp s.lim
  have hm := Lift.of_limit (n := 2) s.scale
  have ht := ((Lift.const 1).add (hm.mul hu)).sub ((((Lift.of_limit hd).mul hm).mul hs).mul hv)
  rw [zero_mul,zero_mul,zero_mul,_root_.sub_zero] at ht
  exact (ht.limit.mono_left inside_le).eventually (lt_mem_nhds hp)

theorem increasing [NeBot F] (h : Match i₀ i₁) (hj : 0 < j) (hm : ScaledMixed F Z ρ i₀ i₁) :
    ∃ H T : ι → ℝ → ℝ, ∃ ε > 0, ∀ᶠ i in F, ∀ t ∈ Ioo 0 ε,
      ShapeAt i₀ i₁ (Z i) (H i) (T i) t := by
  obtain ⟨A,C,V,⟨l,ha,h₀⟩,hc,hv,he⟩ := s.factor h hm
  obtain ⟨⟨P,hP,hp⟩,Q,hQ,hq⟩ := s.powers_positive i₀ i₁
  have hK := mul_pos hj (add_pos (pos_pos p.a) (pos_pos (-p.a)))
  have hk := s.gapZ_limit i₀ i₁
  simp only [gapZ_eq] at hk
  have hJ : 0 < (J:ℝ) := by exact_mod_cast i₀.power
  have hC := div_pos hK i₀.Up
  have hg := Three.increasing hJ hP hQ hK h₀ hC hp hq hk s.scale ha hc
  let H (i : ι) := Hform i₀ i₁ (Z i) (ρ i) (A i) (C i)
  let T (i : ι) := Htest i₀ i₁ (Z i) (ρ i) (A i) (C i)
  refine ⟨H,T,inside_interval (F := F) (P := fun y => ShapeAt i₀ i₁ (Z y.1) (H y.1)
    (T y.1) y.2) ?_⟩
  filter_upwards [he,inside_near he,inside_time,tendsto_fst.eventually s.positive,
    s.shifted i₁ ha hc h₀,ha.diff.filter_mono inside_le,hc.diff.filter_mono inside_le,
    hv.diff.filter_mono inside_le,(hc.limit.mono_left inside_le).eventually (lt_mem_nhds hC),hg]
    with y hy hn ht hs hd hA hC' hV hv' hi
  exact Peak.shape ht hs hy.2.1 hv' hy.1 hd hA hC' hV.differentiableAt
    (hn.mono fun _ hu => hu.2.2) hi.1 hi.2.1 hi.2.2

end Ratios
end CrossZero.UpperArc.Peak
