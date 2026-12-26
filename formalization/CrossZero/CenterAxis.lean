module

public import CrossZero.CenterScale

@[expose] public section

/-! Regular finite turns on the second centre locus are open.
No approach to a bottom stop occurs on this locus here. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Center
open Horizontal Defect
variable {n N : ℕ} {v c a k T M : ℝ}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}

abbrev Slice := Triple × ℝ

def axis (c : ℝ) (x : Slice) := raw c x.1 x.2 0 0 0

lemma axis0 (c a k T : ℝ) : axis c (basePt k T,a) = (atLimit a k,T) := adjust0 _ _ _ _

lemma axis_c (c a k T : ℝ) :
    ContinuousAt (axis c) (basePt k T,a) :=
  (adjust_c c a k T 1).continuousAt.comp (x := (basePt k T,a))
    (f := fun x : Slice => (((x,0),0),0))
    (((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const).prodMk continuousAt_const)

lemma axis_swap (c : ℝ) (x : Slice) : swap (axis c x) = axis c (x.1,-x.2) := by
  simp [swap,axis,raw,Settings.flip,Settings.m,Settings.a,Settings.b,Settings.k,Settings.g,Settings.δ]

lemma axis_ordinary (h : Regular k T) (a : ℝ) : OrdinaryAt (data a k) T := by
  refine ⟨rfl,rfl,h.foot_pos a,?_⟩
  have hh := (h.foot_spec a).1.2
  rw [D_dual] at hh
  exact hh

lemma axis_live (hM : Fits M a k) (f : Side w c v a k T) :
    ∀ᶠ x in 𝓝 (basePt k T,a), x.1 ∈ cone → f.Live (axis c x) := by
  obtain ⟨C,_,he⟩ := f.ordinary (p := data a k) (axis_ordinary f.entrance.reg a) hM
  let z (x : Slice) := normalized c x.1 x.2 0 0 0
  have hc : ContinuousAt z (basePt k T,a) :=
    (normal_c c k T a 0 0 0 1).continuousAt.comp (x := (basePt k T,a))
      (f := fun x : Slice => (((x,0),0),0))
      (((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const).prodMk continuousAt_const)
  have ht := hc.tendsto
  have hz : z (basePt k T,a) = (0,data a k,T) := by
    simp only [z,normalized,normal0,zero_sub,zero_add];rfl
  rw [hz] at ht
  filter_upwards [ht.eventually he] with x hx hm
  have hh := (hx hm rfl).1
  simp only [z,raw_eq,mul_zero] at hh
  exact hh

lemma axis_both (hM : Fits M a k) (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (basePt k T,a), x.1 ∈ cone → Both f g (axis c x) := by
  have ht : ContinuousAt (fun x : Slice => (x.1,-x.2)) (basePt k T,a) := by fun_prop
  filter_upwards [axis_live hM f,ht.eventually (axis_live hM.neg g)] with x hx hy hm
  exact ⟨hx hm,by rw [axis_swap];exact hy hm⟩

lemma axis_phase (hc : 0 < c) (a k T : ℝ) :
    ∀ᶠ x in 𝓝 (basePt k T,a), x.1 ∈ cone →
      ((axis c x).1.actual c).phaseDefect = 0 := by
  filter_upwards [continuousAt_fst.eventually (ok c k T)] with x hx hm
  simpa [axis] using defect hx hc hm x.2 0 0 0

lemma axis_exact (hM : Fits M a k) (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (basePt k T,a), x.1 ∈ cone →
      ((axis c x).1.actual c).f (Q c (axis c x)) = 0 ∧
        ∀ d, ((axis c x).1.actual c).D d =ᶠ[𝓝 (Q c (axis c x))] fun _ => 0 := by
  have ht := (axis_c c a k T).tendsto
  rw [axis0] at ht
  filter_upwards [ht.eventually (exact_center f g),axis_phase f.exit.scale a k T,
    axis_both hM f g] with x hx he hb hm
  exact hx hm (he hm) rfl (hb hm).passes'

end CrossZero.UpperArc.Center
