module

public import CrossZero.PeakFibre

@[expose] public section

/-! Absorb the mixed contribution into two time-independent
endpoint combinations, without dividing by a possibly tiny endpoint. -/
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

theorem Balanced.mixedControl (s : Balanced F X a G A) (h : Match f g) :
    MixedControl F (chartZ c ∘ X) f g := by
  obtain ⟨M,hM,hs⟩ := s.solve h
  obtain ⟨U,V,H,hU,hV,hH,he⟩ := mixed_factors h G A
  have h₀ := lift_axes s.lim hH
  have h₁ := (lift_axes s.lim hU).add ((Lift.of_limit
    (continuousAt_snd.snd.fst.tendsto.comp hM)).mul h₀)
  have h₂ := (lift_axes s.lim hV).add ((Lift.of_limit
    (continuousAt_snd.snd.snd.tendsto.comp hM)).mul h₀)
  have hp := ((Lift.of_limit (continuousAt_fst.fst.tendsto.comp hM)).mul h₁).add
    ((Lift.of_limit (continuousAt_snd.fst.fst.tendsto.comp hM)).mul h₂)
  have hq := ((Lift.of_limit (continuousAt_fst.snd.tendsto.comp hM)).mul h₁).add
    ((Lift.of_limit (continuousAt_snd.fst.snd.tendsto.comp hM)).mul h₂)
  refine ⟨_,_,⟨_,hp⟩,⟨_,hq⟩,?_⟩
  have ht : Tendsto (fun y : ι × ℝ => adjustTime (X y.1) y.2) (Inside F)
      (𝓝 (origin a (-1) 0 G A,0)) :=
    ((adjustTime_c (n := 1)).continuous.tendsto ((origin a (-1) 0 G A,(0:ℝ)),0)).comp
      (((s.lim.comp tendsto_fst).prodMk_nhds tendsto_snd).mono_left inside_le)
  filter_upwards [ht.eventually he,tendsto_fst.eventually hs,tendsto_fst.eventually s.rad,
    inside_time] with y hy hm hr ht'
  have hx := hy ⟨hr,ht'⟩
  rw [chartZ_time] at hx
  simp only [sampled,Function.comp_apply,hx]
  let x := X y.1
  let z := adjustTime x y.2
  let m := M y.1
  change x.1.2*U z+coef x.1*V z+x.2*H z =
    endDiff f g x*(m.1.1*(U z+m.2.2.1*H z)+m.2.1.1*(V z+m.2.2.2*H z))+
    endOdd f x*(m.1.2*(U z+m.2.2.1*H z)+m.2.1.2*(V z+m.2.2.2*H z))
  obtain ⟨hA,hG,hd⟩ := (show Solves f g x m from hm)
  rw [hd,hA,hG]
  ring

end CrossZero.UpperArc.Peak
