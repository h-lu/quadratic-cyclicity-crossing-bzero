module

public import CrossZero.CuspCornerOpen

@[expose] public section

/-! At a stop the numerator has a common factor equal to the
distance from the root. The clock and the left speed have it too. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}
open Peak (atTime)

def cornerD (h : Pair W c v) (z : Zoom) :=
  (UpperArc.field c z).D (scaleD c z) ∘ h.level z

def CornerSlope (h : Pair W c v) (z : Zoom) :=
  ∃ q, HasDerivAt (cornerD h z) q z.2.2 ∧
    q*(h.m (zoom z)*h.pl z*h.pr z) = -h.num z ∧ 0 < h.m (zoom z)*h.pl z*h.pr z

lemma slope_cancel {d q m l r n : ℝ} (hd : 0 < d) (hq : q < 0) (hm : 0 < m)
    (hl : 0 < l) (hr : 0 < r) :
    d*(-1/(q*m*l*r)/d*n)*q*(m*l*r) = -n := by
  field_simp [hq.ne]

lemma corner_slope (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), h.valid z → CornerSlope h z := by
  have ht := Pair.zoom_t hd hk ha
  filter_upwards [h.key hd hk ha,ht.eventually h.gates] with z hi hg hv
  obtain ⟨he,hh,hm,hl,hr⟩ := hi hv
  have hq : DifferentiableAt ℝ (h.level z) z.2.2 :=
    (hg hv.1.2).2.2.choose_spec.2.differentiableAt
  have hd' : 0 < scaleD c z := pow_pos (mul_pos h.scale hv.1.1) _
  have hu := ((hv.2.D_smooth (scaleD c z)).here.differentiableAt (by simp)).hasDerivAt
  refine ⟨_,hu.comp z.2.2 (h := h.level z) hq.hasDerivAt,?_,mul_pos (mul_pos hm hl) hr⟩
  rw [Params.D_deriv_factor,he,Pair.action,show atTime z z.2.2 = z from rfl,
    show ((zoom z).1,z.2.2) = zoom z from rfl]
  exact slope_cancel hd' hh hm hl hr

def cornerGain (h : Pair W c v) (z : Zoom) := h.V (zoom z) -
  scaleD c z*h.leftSlope h.edgeTime z*h.E (zoom z)
def cornerPrice (h : Pair W c v) (z : Zoom) :=
  h.rateM (zoom z)*h.leftSlope h.edgeTime z*h.pr z
def cornerSurplus (h : Pair W c v) (z : Zoom) :=
  cornerGain h z*h.pr z-h.rrate (zoom z)*h.leftSlope h.edgeTime z

lemma corner_exact (h : Pair W c v) (hz : h.edgeValue z = 0) :
    h.num z = -h.width z*cornerSurplus h z ∧
    h.m (zoom z)*h.pl z*h.pr z = h.width z^2*cornerPrice h z := by
  have hl : h.lrate (zoom z) = h.width z*h.V (zoom z) := rfl
  rw [Pair.num,sectionN,hl,h.from_edge,hz,zero_add,h.m_eq,cornerPrice,cornerSurplus,cornerGain,
    Pair.E]
  constructor <;> ring

lemma corner_lower (hv : h.valid z) (hs : CornerSlope h z) (hz : h.edgeValue z = 0)
    {ε : ℝ} (he : ε*cornerPrice h z ≤ cornerSurplus h z) :
    ∃ q, HasDerivAt (cornerD h z) q z.2.2 ∧ ε ≤ h.width z*q := by
  obtain ⟨q,hq,hh,hp⟩ := hs
  have hw := h.width_pos hv.1
  obtain ⟨h₁,h₂⟩ := corner_exact h hz
  refine ⟨q,hq,le_of_mul_le_mul_right ?_ hp⟩
  rw [mul_assoc (h.width z),hh,h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (h.width z))]

end CrossZero.Cusp
