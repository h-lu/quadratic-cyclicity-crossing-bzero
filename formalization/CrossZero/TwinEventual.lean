module

public import CrossZero.TwinClimb

@[expose] public section

/-! Select the ordinary cut first, then the small endpoint
tolerance. No common lower bound on the two speeds is used. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {N : ℕ} {v c a k T M β γ : ℝ} {x : Data}
  {b : Chart (outer M) (3+1)} {w : Weight b (N+1)}

lemma height_c : Continuous height := by unfold height;fun_prop
lemma radius_c : Continuous radius := by unfold radius;fun_prop

theorem positive (h : Touch (bounded a k β γ) T) (hM : Fits M a k)
    (f : Side w c v a k T) (g : Side w c v (-a) k T) (hf : a = 0 → f.L = g.L) :
    ∀ᶠ x in 𝓝 (ref a k β γ T), 0 < radius x → 0 < mag x → 0 ≤ tilt x →
      |drift x| ≤ c*radius x*mag x → (field c (Z x)).passes (heightQ c (Z x)) →
      testD c (Z x) = 0 →
      Both f g (zoom (Z x)) ∧ 0 < tilt x ∧ 0 < numerator f g (Z x) := by
  let p := ref a k β γ T
  obtain ⟨κ,hκ,ε,he,μ,hu,L,hl,hw⟩ := window h f g hf
  have ht : ∀ᶠ s in 𝓝[<] T, ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc s (height x),
      Window f g κ ε μ L (level x t) := band hw
  obtain ⟨s,⟨h₁,C,_,h₂⟩,hs⟩ :=
    ((ht.and (cut_bound h hM f g hf)).and (Ioo_mem_nhdsLT (show T-1 < T by linarith))).exists
  let R := (T-s)/2
  have hR : 0 < R := half_pos (sub_pos.mpr hs.2)
  obtain ⟨η,hη,hη',hC⟩ := choose_cut hR (show 0 < μ*ε/(L+1)^2 by positivity) C
  have h₃ : ∀ᶠ x in 𝓝 p, height x-s ∈ Icc R 1 := by
    have hh : ContinuousAt (fun x => height x-s) p := height_c.continuousAt.sub continuousAt_const
    exact hh.eventually (Icc_mem_nhds (half_lt_self (sub_pos.mpr hs.2)) (by
      change T-s < 1
      linarith [hs.1]))
  have h₄ : ∀ᶠ x in 𝓝 p, c*radius x < 1 :=
    (continuousAt_const.mul radius_c.continuousAt).eventually
      (gt_mem_nhds (show c*radius p < 1 by change c*0 < 1;simp))
  have h₅ := (leftP_c f β γ).continuousAt.eventually (gt_mem_nhds
    ((leftP_zero h f).trans_lt hη))
  have h₆ := (rightP_c g β γ).continuousAt.eventually (gt_mem_nhds
    ((rightP_zero h g).trans_lt hη))
  filter_upwards [hw,h₁,h₂,h₃,h₄,h₅,h₆] with x hx hb hc hy hi hp hq hr hm ha hd hv hz
  have hh := (hx.valid hr).2.2.mp hv
  have hδ := hd.trans (mul_le_of_le_one_left hm.le hi.le)
  exact ⟨hh,end_sign (x := x) hκ he hu hl hη hm hr hb hh hp.le hq.le
    hR hη' hC hy ha hd (hc hr hδ) hz⟩

end CrossZero.UpperArc.Twin
