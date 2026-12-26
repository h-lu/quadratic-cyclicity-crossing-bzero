module

public import CrossZero.LoopHalf

@[expose] public section

/-! The limiting outgoing section has an actual bottom passage
whenever its limiting foot is ordinary. The section and normal
amplitude here can be chosen independently of the displacement
calculation, since both parts use the original field and first hit. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal
variable {a c M v : ℝ} {J N : ℕ} {p : Settings}
    {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
    {ι : Type*} {F : Filter ι} {R : ι → ℝ} {Z : ι → Settings}

def Shot.Outlet (_ : Shot w c v a J) :=
  Section.near b c (ref a) (line (-1) (pos (-a)) 0)

theorem Shot.follows (f : Shot w c v p.a J) (he : f.Outlet)
    (hM : 1 ≤ M) (hn : ‖ref p.a‖ < M) (hd : p.δ = 0) (hk : p.k = -1)
    (ho : Ordinary p (pos (-p.a))) (hr : Tendsto R F (𝓝[>] 0)) (hz : Tendsto Z F (𝓝 p))
    (hm : ∀ᶠ i in F, (Z i).m = 1) (hneg : ∀ᶠ i in F, ((Z i).actual (c*R i)).k ≤ 0) :
    ∀ᶠ i in F, Frame.Follows f.e J ((Z i).stretch (R i)) := by
  have hc := f.exit.scale
  have hj := f.power
  have hp : Tendsto (fun U : ℝ => U^J) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : ContinuousAt (fun U : ℝ => U^J) 0 := by fun_prop
      simpa [hj.ne'] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) h
    filter_upwards [self_mem_nhdsWithin] with U hU
    exact pow_pos (show 0 < U from hU) J
  obtain ⟨U,⟨d⟩,h₁,h₂,h₃⟩ := ((f.u.launches hc hj f.order).and
    (hp.eventually ((f.u.landings (b := b) le_rfl hc he).and
      ((f.u.axis_safe hc).and (eventually_mem_set.mpr self_mem_nhdsWithin))))).exists
  obtain ⟨v',⟨l⟩,hv⟩ := (h₁.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT
    (f.level.1.trans_le f.level.2)))).exists
  have hv' := Ioo_subset_Ioc_self hv
  have ht : Tendsto (fun i => ((Z i).stretch (R i),(0:ℝ))) F (𝓝 (ref p.a,0)) := by
    have h := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,(0:ℝ))
    rw [zoom_zero hd,hk] at h
    exact h.comp ((hr.mono_right nhdsWithin_le_nhds).prodMk_nhds
      (hz.prodMk_nhds tendsto_const_nhds))
  have hl := l.smooth.continuousAt.tendsto.comp ht
  rw [l.value] at hl
  have hX := (hr.mono_right nhdsWithin_le_nhds).prodMk_nhds (hz.prodMk_nhds hl)
  have h₀ : ‖atLimit p.a p.k‖ < M := by rw [hk];exact hn
  obtain ⟨_,_,hh⟩ := w.ordinary_near (by decide) (Nat.succ_pos _) hM h₀ hd ho
    (by rw [hk];exact f.exit) (by rw [hk];exact f.norm) (by rw [hk];exact f.valid) hv'
  filter_upwards [ht.fst_nhds.eventually (d.follows hc h₃),ht.fst_nhds.eventually h₂,
    ht.eventually l.move,hX.eventually hh,hr.eventually self_mem_nhdsWithin,hm,hneg]
    with i hi hsafe hl' hh' hr' hm' hn'
  have hm₁ : 0 < ((Z i).stretch (R i)).m := by rw [Settings.stretch_m,hm',mul_one];exact hr'
  rw [← Settings.stretch_real] at hn'
  refine @hi hm₁ hn' ?_ hsafe
  have h := hh' hr' hm'
  have hcl := h.valid.ready.clear h.interior hv' h.domain
  obtain ⟨T,hT,γ,hγ,h0,h1,ha⟩ := hl' hm₁
  exact hcl.prepend hT hγ h0 h1 fun t ht hh => by linarith [ha t ht,hh.2]

end CrossZero.UpperArc.Peak
