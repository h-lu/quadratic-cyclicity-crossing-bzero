module

public import CrossZero.LargeNumerator

@[expose] public section

/-! The two column determinant gives a signed estimate near
a=0. Away from a=0 the limiting numerator suffices on its own. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Far
open Horizontal
variable {N : ℕ} {v c a k T M β : ℝ}
  {b : Chart (outer M) (2+1)} {w : Weight b (N+1)}

def size (x : Data) := |x.1.2| + |x.1.1.2|
def H (c : ℝ) (x : Data) := c*x.1.1.1.1.1

lemma axis_vanish (hM : Fits M 0 k) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T)
    (β : ℝ) : ∀ᶠ x in 𝓝 (ref 0 k β T), cone x →
      Dcomp f g (x₀ x) = 0 ∧ Ncomp f g (x₀ x) = 0 := by
  have ht : Tendsto (unpack ∘ x₀) (𝓝 (ref 0 k β T)) (𝓝 ((0:ℝ),preset 0 k 0,T)) :=
    ((unpack_c (r := 1)).continuous.comp (show Continuous x₀ by unfold x₀;fun_prop)).tendsto _
  filter_upwards [ht.eventually ((preset_far 0 k (β := 0) (by norm_num)).vanish hM f g)]
    with x hx hp
  exact hx hp.1 hp.2 rfl rfl rfl rfl

lemma sym_direction (hb : |β| < 2) (hM : Fits M 0 k) (f : Side w c v 0 k T)
    (g : Side w c v (-(0:ℝ)) k T) :
    ∀ᶠ x in 𝓝 (ref 0 k β T), cone x → 0 < size x → |x.2| ≤ H c x*size x →
      testD c (unpack x) = 0 → x.1.1.2 * Ncomp f g x < 0 := by
  obtain ⟨C,hC,hv⟩ := (preset_far 0 k hb).estimate hM f g
  let y := ref 0 k β T
  let D := Dcomp f g
  let N := Ncomp f g
  obtain ⟨hp,hq,hw⟩ := parts_c (smooth_D hb f g) (smooth_D (by norm_num) f g)
  obtain ⟨hj,hs,hl⟩ := parts_c (smooth_N β f g) (smooth_N 0 f g)
  let ε (x : Data) := (C+|dPart D x|)*H c x
  let η (x : Data) := |dPart N x| * H c x
  let det (x : Data) := bPart D x*aPart N x - aPart D x*bPart N x
  let left (x : Data) :=
    (|bPart D x|+|aPart D x|)*(|bPart N x| * ε x+|bPart D x| * η x)
  let right (x : Data) := det x*(|bPart D x|-ε x)
  have hc : ContinuousAt (H c) y := by unfold H;fun_prop
  have hε : ContinuousAt ε y := (continuousAt_const.add hw.abs).mul hc
  have hη : ContinuousAt η y := hl.abs.mul hc
  have ht : ContinuousAt det y := (hp.mul hs).sub (hq.mul hj)
  have h₁ : ContinuousAt left y :=
    (hp.abs.add hq.abs).mul ((hj.abs.mul hε).add (hp.abs.mul hη))
  have h₂ : ContinuousAt right y := ht.mul (hp.abs.sub hε)
  have hd : 0 < det y := determinant hb f g
  have hu : bPart D y < 0 := bPart_neg hb f g
  have hh : left y < right y := by
    have hz : H c y = 0 := mul_zero _
    simp only [left,right,ε,η,hz,mul_zero,add_zero,_root_.sub_zero]
    exact mul_pos hd (abs_pos.mpr hu.ne)
  have hf : Tendsto unpack (𝓝 y) (𝓝 ((0:ℝ),preset 0 k β,T)) :=
    (unpack_c (r := 1)).continuous.tendsto _
  filter_upwards [hf.eventually hv,axis_vanish hM f g β,hp.eventually (gt_mem_nhds hu),
    ht.eventually (lt_mem_nhds hd),h₁.eventually_lt h₂ hh] with x he hz hp' ht' hh' hx hm hδ hr
  obtain ⟨hd₀,hn₀⟩ := hz hx
  have he' : |testD c (unpack x)-D x| ≤ C*|x.2| := (he hx.1 hx.2 rfl).2
  rw [hr,zero_sub,abs_neg,split D x hd₀] at he'
  exact orient_det hp' ht' hm hh' (error_value hδ he' hC) (error_num hδ (split N x hn₀))

lemma direction (hb : |β| < 2) (hM : Fits M a k) (f : Side w c v a k T)
    (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (ref a k β T), cone x → 0 < size x → |x.2| ≤ H c x*size x →
      testD c (unpack x) = 0 → x.1.1.2 * Ncomp f g x < 0 := by
  by_cases ha : a = 0
  · subst a
    exact sym_direction hb hM f g
  have hn : a*Ncomp f g (ref a k β T) < 0 := by
    rw [ref_N]
    convert neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_ne_zero ha)
      (f.entrance.reg.factorN_pos a)) (f.entrance.reg.slopeS_pos a)) using 1
    ring
  have hc : ContinuousAt (fun x : Data => x.1.1.2 * Ncomp f g x) (ref a k β T) :=
    continuousAt_fst.fst.snd.mul (smooth_N β f g).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds hn)] with x hx _ _ _ _
  exact hx

end CrossZero.UpperArc.Far
