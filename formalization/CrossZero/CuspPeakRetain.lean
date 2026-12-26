module

public import CrossZero.CuspPeakFeet

@[expose] public section

/-! At a fixed parameter in the positive sector, a limiting high
turn in the peak chart survives as a real interior turn. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w₀ : Record} {I : Filter Record} {A : Record → Zoom} {M t y : ℝ}

variable {ε : ℝ}

lemma peak_retain [NeBot I] (s : Inner I A w₀ z M)
    (k₀ : Fixed c w₀ z) (h : SideCondition f g z)
    (hb : PeakBand f g M ε z)
    (he : ∀ᶠ u in I, PeakPoint f g (A u) u.1 (level u) ∧ PeakBand f g M ε (A u) ∧
      (A u).2.2 < ε) (ht : z.2.2 < ε)
    (hL : z.2.2 = 0 → f.endpoint z = 0)
    (hw : z.2.2 = 0 → 0 < g.endpoint (revZ z) → Wall f g z) : Retained w₀ := by
  have hn : 0 ≤ z.2.2 := ge_of_tendsto s.index.snd_nhds.snd_nhds
    (he.mono fun _ hu => hu.1.both.left.good.time.le)
  rcases hn.eq_or_lt with hz|hp
  · have hz := hz.symm
    have hl := hL hz
    obtain ⟨η,hη,hq⟩ := hw hz (h.2.2.2.resolve_left hl.not_gt)
    exfalso
    apply log_wall (f := peakD f z) (a := 0) hη
    filter_upwards [h.inward hz hl,hq,Ioo_mem_nhdsGT (hz ▸ ht : 0 < ε)] with t hr hq ht'
    obtain ⟨hh,hd⟩ := peak_earlier s hz hb (he.mono fun _ hi => ⟨hi.1,hi.2.1⟩) ht' hr
    obtain ⟨q,hv,hu⟩ := surplus_near (z := atTime z t) hh k₀.pos hl hq
    rw [_root_.sub_zero]
    refine ⟨?_,q,hv,hu⟩
    rw [peakD,Function.comp_apply,Params.D_factor]
    exact mul_nonneg (sq_nonneg _) hd
  have hh := (hb _ ⟨hp,ht⟩).1
  refine s.probe_limit hh.probe hh.top k₀.field ?_ (h.one hp)
  filter_upwards [he] with u ⟨hi,hj,hk⟩
  exact ⟨hi.height,hi.field,(hj _ ⟨hi.both.left.good.time,hk⟩).1.probe⟩

end CrossZero.Cusp
