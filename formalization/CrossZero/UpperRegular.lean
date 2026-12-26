module

public import CrossZero.UpperClear

@[expose] public section

/-! Regularity of all nearby high turns and transversality of
the true bottom hits, independent of closure. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {K : Set BasePoint} {v c a k T : ℝ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

def testTurn (c : ℝ) (x : Family) :=
  (scaled c x.1 (cart x.1.k (startPoint c x.1 x.2))).1

lemma testTurn_limit (c a k T : ℝ) : testTurn c (atLimit a k,T) = -T*base k T := by
  rw [testTurn,start_limit,scaled_zero]
  simp only [linear,cart,base,Prod.smul_fst,smul_eq_mul,
    show (atLimit a k).k = k from rfl]
  ring

lemma testTurn_eq (hc : 0 < c) (hm : 0 < x.1.m) (ht : Regular x.1.k x.2) :
    testTurn c x = (c*x.1.m)^2*(x.1.actual c).Gq (Q c x) := by
  have hp := ht.1
  have hb := ht.2
  simp only [testTurn,scaled,startPoint,cart,Settings.actual,Q,Params.Gq,G,Params.B,Params.k,
    Params.b,Params.α,Params.δ]
  field_simp
  ring

lemma regular_near (hc : 0 < c) (a : ℝ) (h : Regular k T) (L : ℝ) :
    ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m →
      L < Q c x ∧ (x.1.actual c).regular (Q c x) := by
  have hd := (start_c (p := atLimit a k) (n := 1) c h).continuousAt
  have hf : ContinuousAt (testTurn c) (atLimit a k,T) := by
    unfold testTurn scaled cart base Settings.a Settings.k Settings.m Settings.b Settings.g Settings.δ
    fun_prop
  have hh : ContinuousAt (fun x : Family => L*(c*x.1.m)^2) (atLimit a k,T) := by
    unfold Settings.m;fun_prop
  have hr : ContinuousAt (fun x : Family => (x.1.k,x.2)) (atLimit a k,T) :=
    continuousAt_fst.snd.fst.fst.prodMk continuousAt_snd
  have he : testTurn c (atLimit a k,T) < 0 := by
    rw [testTurn_limit];exact mul_neg_of_neg_of_pos (neg_neg_of_pos h.1) h.2
  filter_upwards [hf.eventually (gt_mem_nhds he),hr.eventually h.near,
    hh.eventually_lt continuousAt_snd (by simpa using h.1)] with x hx ht hl hm
  have hp := pow_pos (mul_pos hc hm) 2
  rw [testTurn_eq hc hm ht] at hx
  exact ⟨(lt_div_iff₀ hp).mpr hl,div_pos ht.1 hp,neg_of_mul_neg_right hx hp.le⟩

namespace Side
variable (f : Side w c v a k T)

def extension (x : Family) := b.floor c x.1 + f.tail x

lemma extension_c : ContDiffAt ℝ (n+2:ℕ) f.extension (atLimit a k,T) :=
  (f.exit.floor_c.comp (atLimit a k,T) (f := Prod.fst) contDiffAt_fst).add f.tail_c

lemma extension_zero : f.extension (atLimit a k,T) = 0 := by
  obtain ⟨R,_,he⟩ := f.small
  rw [extension,f.exit.floor_zero,he]
  simp

lemma transverse : ∀ᶠ x in 𝓝 (atLimit a k,T), f.Live x →
    (x.1.actual c).transShot 1 (Q c x) := by
  let z (x : Family) : Plane := (0,f.extension x-1)
  have h₁ := Params.field_continuous.continuousAt.comp
    (f := fun x : Family => x.1.actual c) (x := (atLimit a k,T))
    ((actual_c (r := 1) c).continuous.continuousAt.comp continuousAt_fst)
  have hz : ContinuousAt z (atLimit a k,T) :=
    continuousAt_const.prodMk (f.extension_c.continuousAt.sub continuousAt_const)
  have hv : ContinuousAt (fun x : Family => ((x.1.actual c).field.eval (z x)).1)
      (atLimit a k,T) := (continuousAt_quadField_eval_comp h₁ hz).fst
  have hp : 0 < (((atLimit a k).actual c).field.eval (z (atLimit a k,T))).1 := by
    simp only [actual_limit,Params.field,Y_eval,z,extension_zero,q]
    norm_num
  filter_upwards [regular_near f.exit.scale a f.entrance.reg 0,
    hv.eventually (lt_mem_nhds hp)] with x hx hu h
  refine ⟨(hx h.good.valid.ready.ratio).1.ne',one_ne_zero,?_,?_⟩
  · rw [one_smul];exact h.clear
  · have he : (x.1.actual c).shot 1 (Q c x) = (((x.1.actual c).shot 1 (Q c x)).1,z x) := by
      have hs := Params.shot_spec (p := x.1.actual c) (Q := Q c x) (σ := 1)
        (by rw [one_smul];exact h.1)
      exact hs.eq_hit.trans (congrArg (fun t => ((x.1.actual c).shot 1 (Q c x) |>.1,
        (0,t-1))) h.value)
    rw [he]
    exact hu

end Side
end CrossZero.UpperArc
