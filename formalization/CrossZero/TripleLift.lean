module

public import CrossZero.TriplePulse

@[expose] public section

/-! Transfer a statement on a neighborhood in the zoom chart
back to the five original coefficients, keeping both scales fixed. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

variable {s t l : ℝ} {z : Zoom} {Z : ι → Zoom} {q : Settings}


lemma field_near {D : Params → Prop} (hc : 0 < c)
    (hr : 0 < z.1) (hm : 0 < (zoom z).1.m)
    (hd : ∀ᶠ z' in 𝓝 z, D (field c z')) : ∀ᶠ p' in 𝓝 (field c z), D p' := by
  have hx : 0 < z.2.1.m := pos_of_mul_pos_right hm hr.le
  have hy := mul_pos hc hr
  have hh := mul_pos hy hx
  let r := c*z.1
  let f (p : Params) : Zoom := (z.1,(physical r (r*z.2.1.m) p 0).1,z.2.2)
  have hf : Continuous f := by
    unfold f physical Params.α Params.k Params.b Params.B Params.δ
    fun_prop
  have he : f (field c z) = z := by
    simp only [f,physical,UpperArc.field,Settings.actual,Params.B,Params.k,Params.b,Params.α,Params.δ,r,
      mul_div_cancel_left₀ _ hy.ne',mul_div_cancel_left₀ _ hh.ne',
      mul_div_cancel_left₀ _ (pow_pos hy 2).ne',mul_div_cancel_left₀ _ (pow_pos hh 2).ne']
  have ht := hf.tendsto (field c z)
  rw [he] at ht
  filter_upwards [ht.eventually hd] with x hx'
  rwa [show field c (f x) = x from physical_field hy hh x 0] at hx'

lemma rising_near (hc : 0 < c) (hr : 0 < z.1) (hm : 0 < (zoom z).1.m)
    (hd : ∀ᶠ z' in 𝓝 z, ∀ T ≥ Q, (field c z').openTurn T →
      0 < deriv ((field c z').D 1) T) : Rising (field c z) Q :=
  field_near (D := fun p => ∀ T ≥ Q, p.openTurn T → 0 < deriv (p.D 1) T) hc hr hm hd

lemma sample_near {D : Zoom → Prop} (ht : z.2.2 = t)
    (hd : ∀ᶠ x in 𝓝 z, D x) :
    ∃ l < t, ∃ r > t, ∀ᶠ x in 𝓝 z, ∀ u ∈ Icc l r, D (Peak.atTime x u) := by
  have h : Tendsto (fun x : Zoom × ℝ => Peak.atTime x.1 x.2) (𝓝 (z,t)) (𝓝 z) := by
    rw [← ht]
    change ContinuousAt _ _
    unfold Peak.atTime
    fun_prop
  obtain ⟨s,hs,u,hu,he⟩ := mem_nhds_prod_iff.mp (h.eventually hd)
  obtain ⟨a,b,hb,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨r,hr,hr'⟩ := exists_between hb.2
  obtain ⟨l,hl,hl'⟩ := exists_between hb.1
  refine ⟨l,hl',r,hr,?_⟩
  filter_upwards [hs] with x hx y hy
  exact he (show (x,y) ∈ s ×ˢ u from
    ⟨hx,hi ⟨hl.trans_le hy.1,hy.2.trans_lt hr'⟩⟩)

end CrossZero.Realization
