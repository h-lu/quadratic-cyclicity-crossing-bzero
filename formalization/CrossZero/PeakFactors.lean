module

public import CrossZero.PeakUnits

@[expose] public section

/-! Exact reduction of the comparison numerator. No division by
a signed endpoint or by the difference of exponents is used. -/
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

def threeN (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (s A C : ℝ) :=
  g.powZ (revZ z)*f.endpoint z*(1+s*A) - f.powZ z*g.endpoint (revZ z)
    + scaleD c z*s*g.endpoint (revZ z)*f.endpoint z*C

private lemma product_identity {s x y L R U V W d e k u v w : ℝ}
    (hm : V-x*e ≠ 0) (hu : U-V = s*u) (hv : x-y = s*v) (hw : W = s*w) :
    x*L*U-y*R*V+d*W*R*L+x*y*((R-L)*e+s*L*k) =
      (V-x*e)*(x*L*(1+s*((u+v*e+y*k)/(V-x*e)))-y*R+d*s*R*L*(w/(V-x*e))) := by
  rw [eq_add_of_sub_eq hu,hw]
  field_simp
  linear_combination x*L*e*hv

theorem Ratios.factor [NeBot F] (s : Ratios F Z ρ p j r) (h : Match i₀ i₁)
    (hm : ScaledMixed F Z ρ i₀ i₁) :
    ∃ A C V : ι → ℝ → ℝ, (∃ l, Lift F 2 A l ∧ 0 < 1+r*l) ∧
      Lift F 2 C (j*(pos p.a+pos (-p.a))/i₀.U (ref p.a,0)) ∧
      Lift F 2 V (i₀.U (ref p.a,0)) ∧
      ∀ᶠ y in Inside F, 0 < V y.1 y.2 ∧ 0 < 1+ρ y.1*A y.1 y.2 ∧
        numerator i₀ i₁ (sampled Z y) =
          V y.1 y.2 * threeN i₀ i₁ (sampled Z y) (ρ y.1) (A y.1 y.2) (C y.1 y.2) := by
  obtain ⟨e,k,⟨e₀,he⟩,⟨k₀,hk⟩,hE⟩ := hm
  obtain ⟨u,⟨u₀,hu⟩,hU⟩ := s.div_units h
  obtain ⟨v,⟨v₀,hv⟩,hV⟩ := s.div_pow h
  obtain ⟨w,hw,hW⟩ := s.W_div h
  obtain ⟨hL,hR⟩ := s.powers i₀ i₁
  obtain ⟨h₁,h₂⟩ := s.units i₀ i₁
  have hD := h₂.sub (hR.mul he)
  rw [zero_mul,_root_.sub_zero] at hD
  have hA := ((hu.add (hv.mul he)).add (hL.mul hk)).div hD i₀.Up.ne'
  have hC := hw.div hD i₀.Up.ne'
  have hf := (Lift.const 1).add ((Lift.of_limit s.scale).mul hA)
  have hb : i₁.U (ref (-p.a),0)-i₀.U (ref p.a,0) = r*u₀ := by
    have ht := (h₁.sub h₂).zero
    apply tendsto_nhds_unique ht
    apply (s.scale.mul hu.zero).congr'
    filter_upwards [hU] with i hi
    exact (hi 0).symm
  have hp : 0 < 1+r*((u₀+v₀*e₀+0*k₀)/i₀.U (ref p.a,0)) := by
    have hv' : r*v₀ = 0 := by
      have ht := (hR.sub hL).zero
      rw [sub_self] at ht
      apply tendsto_nhds_unique (s.scale.mul hv.zero)
      apply ht.congr'
      filter_upwards [hV] with i hi
      exact hi 0
    rw [← mul_div_assoc,← (div_self i₀.Up.ne' : i₀.U (ref p.a,0)/_ = 1),← add_div]
    apply div_pos _ i₀.Up
    convert i₁.Up using 1
    linear_combination -hb + e₀*hv'
  refine ⟨_,_,_,⟨_,hA,hp⟩,hC,hD,?_⟩
  filter_upwards [hD.limit.mono_left inside_le |>.eventually (lt_mem_nhds i₀.Up),
    hf.limit.mono_left inside_le |>.eventually (lt_mem_nhds hp),hE,
    tendsto_fst.eventually hU,tendsto_fst.eventually hV,tendsto_fst.eventually hW]
    with y hd ha hz h₃ h₄ h₅
  refine ⟨hd,ha,?_⟩
  rw [expand,hz,threeN]
  exact product_identity hd.ne' (h₃ y.2) (h₄ y.2) (h₅ y.2)

end CrossZero.UpperArc.Peak
