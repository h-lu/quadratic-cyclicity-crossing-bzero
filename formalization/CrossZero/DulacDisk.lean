module

public import CrossZero.NestCount
public import FourCycles.OrderedFour

@[expose] public section

/-! A certificate on periodic images. A focus surrounded by any periodic
orbit of a quadratic field must have an enclosing periodic image whose
multiplier is at least one if the focus is attracting. The horizontal
direction is a real direction of the quadratic part. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
namespace Dulac
open FourCycles.Confinement

lemma trace_eq (X : QuadField) (z : Plane) : (asField X).trace z = X.div z := by
  simp only [asField, FourCycles.Field.trace, FourCycles.Poly.dx, FourCycles.Poly.dy, QuadField.div]
  ring

theorem noncontracting {X : QuadField} {a : Plane} {Γ : Orbit}
    (ht : (asField X).T (1,0) = 0)
    (he : X.eval a = 0) (hd : X.div a < 0) (hΓ : IsPeriodicOrbit X Γ)
    (hs : Surrounds Γ a) :
    ∃ T > (0 : ℝ), ∃ z : ℝ → Plane, (∀ t, HasDerivAt z (X.eval (z t)) t) ∧
      Function.Periodic z T ∧ IsPeriodicOrbit X (range z) ∧ Surrounds (range z) a ∧
      1 ≤ Real.exp (∫ t in 0..T, X.div (z t)) := by
  let F := asField X
  have he' : F.eval a = 0 := by rwa [show F = asField X from rfl,asField_eval]
  have hp : F.PeriodicOrbit Γ := asField_periodic.mpr hΓ
  obtain ⟨z,hz,hm,⟨T,hT,hper⟩,rfl⟩ := hp
  let L : FourCycles.Loop F := ⟨z,hz,hm,T,hT,hper⟩
  have hp' : F.PeriodicOrbit (range z) := asField_periodic.mpr hΓ
  have hg := FourCycles.enclosed_good (L := L) hs he'
  obtain ⟨v⟩ := FourCycles.NestAnnulus.radius L ht he' hs
  have hr := disk_return hp' hs he' ht v.pos v.hit
  have hf := periodic_fixed hp' hs he' ht v.pos v.hit
  have hsink : F.attractingFocus a := ⟨hg,by rw [show F = asField X from rfl,trace_eq]; exact hd⟩
  obtain ⟨r,⟨hr₀,hr₁⟩,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT v.pos)).and
    ((sink_sign hsink).filter_mono nhdsWithin_le_nhds)).exists
  have hder (x : ℝ) (hx : x ∈ Icc r v.r) : DifferentiableAt ℝ (delta F a) x :=
    ((hr x ⟨hr₀.trans_le hx.1,hx.2⟩).regular he').1.differentiableAt.sub differentiableAt_id
  obtain ⟨x,hx,h₀,h₁⟩ := ascending_zero hr₁ hder
    (hn (hr _ ⟨hr₀,hr₁.le⟩)).le (by unfold delta; rw [hf,sub_self])
  have h := hr x ⟨hr₀.trans_le hx.1,hx.2⟩
  obtain ⟨Γ',hi,hc⟩ := h.orbit he' (sub_eq_zero.mp h₀)
  have hm' : FourCycles.launch a x ∈ Γ' ∩ FourCycles.markRay a := by rw [hi]; exact mem_singleton _
  have hs' := periodic_inside hc.1 hg ht hm'.1
  obtain ⟨U,hU,y,hy,hy',eq,_,hmu⟩ := hc.multiplier
  rw [delta_eq h he',hmu,sub_nonneg] at h₁
  refine ⟨U,hU,y,?_,hy',eq.symm ▸ asField_periodic.mp hc.1,eq.symm ▸ hs',?_⟩
  · rwa [FourCycles.Field.Solution,show F = asField X from rfl,asField_eval] at hy
  simpa only [F,trace_eq] using h₁

end Dulac
end CrossZero
