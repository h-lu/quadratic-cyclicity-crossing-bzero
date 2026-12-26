module

public import CrossZero.PoleTriangle
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! From the radial exit to the regular projected section. At the
reference ray the offset is exactly w/U on t=U. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole.Branch
open Horizontal Equator
variable {a c U v l : ℝ} {r : Root c a l} {K : Set BasePoint} {n : ℕ} (u : Branch r)
  {b : Chart K (n+1)}

def height (U : ℝ) := (1-U)/U

lemma outgoing : ∀ᶠ U in 𝓝[>] (0:ℝ), Regular 1 (height U) ∧
    ContDiffAt ℝ 16 (u.out U) (ref a,0) ∧
    u.out U (ref a,0) = UpperArc.line 1 l (height U) ∧
    ∀ w : ℝ, off 1 l (u.out U (ref a,w)) = w/U := by
  have ht : Tendsto (fun U : ℝ => (ref a,U)) (𝓝[>] 0) (𝓝 (tip a)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT one_pos,ht.eventually (u.smooth.eventually (by simp)),
    u.const_ref.filter_mono nhdsWithin_le_nhds] with U hU hc hg
  have hp : 0 < U := hU.1
  have hh : 0 < height U := div_pos (sub_pos.mpr hU.2) hp
  have hl := r.ray.pos
  refine ⟨⟨hh,by unfold UpperArc.base;positivity⟩,?_,?_,?_⟩
  · have hs : ContDiffAt ℝ 16 (fun x : Family => slope c x.1) (ref a,0) :=
      (slope_c c a 16).comp (ref a,0) (f := @Prod.fst Settings ℝ) contDiffAt_fst
    have hv := hc.comp (ref a,0) (f := fun x : Family => (x.1,U)) (by fun_prop)
    exact (((hv.sub contDiffAt_snd).neg).div contDiffAt_const hp.ne').prodMk
      (contDiffAt_const.div (hs.mul contDiffAt_const) (by simp only [slope_ref,one_mul];exact hp.ne'))
  · simp only [out,loc,proj,angle,hg,_root_.sub_zero,slope_ref,UpperArc.line,UpperArc.base,height,one_mul,Prod.mk.injEq,and_true]
    field_simp
    ring
  intro w
  simp only [out,loc,proj,angle,hg,slope_ref,off,UpperArc.base,one_mul]
  field_simp
  ring

structure Landing (b : Chart K (n+1)) (U v : ℝ) where
  L : Family → ℝ
  smooth : ContDiffAt ℝ 10 L (ref a,0)
  value : L (ref a,0) = l
  positive : 0 < Saddle.lastD L (ref a,0)
  aligned : ∀ᶠ x in 𝓝 (Triangle.start a 1 l), Triangle.On c x.1 x.2 → L (x.1,0) = x.2.2.2
  move : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m →
    Above (x.1.actual c).field (original (c*x.1.m) (u.out U x)) (b.read c x.1 (x.1.m*L x) v)

def launch (U : ℝ) (x : Family) : Bridge.Launch := (x.1,u.out U x)

lemma landing (hu : 0 < U) (hn : 8 ≤ n) (hc : ContDiffAt ℝ 16 (u.out U) (ref a,0))
    (he : u.out U (ref a,0) = UpperArc.line 1 l (height U))
    (hoff : ∀ w : ℝ, off 1 l (u.out U (ref a,w)) = w/U)
    (g : Bridge.Passage b c v a 1 l (height U)) (hg : Bridge.Aligned g)
    (ha : ∀ᶠ x in 𝓝 (Triangle.start a 1 l), Triangle.On c x.1 x.2 →
      barrier x.2.1 x.2.2.2 (u.out U (x.1,0)) = 0) :
    Nonempty (u.Landing b U v) := by
  have h₀ : u.launch U (ref a,0) = Bridge.init a 1 l (height U) :=
    Prod.ext rfl he
  have hl : ContDiffAt ℝ 16 (u.launch U) (ref a,0) := contDiffAt_fst.prodMk hc
  have hs := g.smooth
  have hm := g.moves
  rw [← h₀] at hs hm
  let L := g.L ∘ u.launch U
  have ht : Tendsto (fun x : Triangle.Info => (u.launch U (x.1,0),x.2)) (𝓝 (Triangle.start a 1 l))
      (𝓝 (Bridge.init a 1 l (height U),(1,-a,l))) := by
    rw [← h₀]
    exact (hl.continuousAt.tendsto.comp
      (show Tendsto (fun x : Triangle.Info => (x.1,(0:ℝ))) (𝓝 (Triangle.start a 1 l)) (𝓝 (ref a,0)) from
        continuousAt_fst.prodMk continuousAt_const)).prodMk_nhds continuousAt_snd
  refine ⟨⟨L,(hs.of_le (by exact_mod_cast (show 10 ≤ n+2 by omega))).comp _
    (hl.of_le (by norm_num)),?_,?_,?_,hl.continuousAt.eventually hm⟩⟩
  · rw [show L (ref a,0) = g.L (u.launch U (ref a,0)) from rfl,h₀,g.value]
  case refine_3 =>
    filter_upwards [ht.eventually hg,ha] with x hx hy h
    exact hx h (hy h)
  obtain ⟨A,hp,hA,hf⟩ := g.offset
  rw [← he] at hp hA hf
  let m (w : ℝ) := u.out U (ref a,w)
  have hc' : ContDiffAt ℝ 16 m 0 :=
    hc.comp (0:ℝ) (f := fun w => (ref a,w)) (by fun_prop)
  have hd : DifferentiableAt ℝ (A ∘ m) 0 :=
    (hA.differentiableAt (by simp)).comp 0 (f := m) (hc'.differentiableAt (by norm_num))
  have hv := (((hasDerivAt_id' (0:ℝ)).div_const U).mul hd.hasDerivAt).const_add l
  have hh : HasDerivAt (fun w => L (ref a,w)) (1/U*A (m 0)) 0 := by
    apply (hv.congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [hc'.continuousAt.eventually hf] with w hw
    change g.L (atLimit a 1,m w) = l+w/U*A (m w)
    rw [hw,show off 1 l (m w) = w/U from hoff w]
  exact hh.deriv.trans_gt (mul_pos (one_div_pos.mpr hu) hp)

theorem landings (hn : 8 ≤ n) (hc : 0 < c)
    (he : Section.near b c (ref a) (UpperArc.line 1 l 0)) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (u.Landing b U v) := by
  filter_upwards [u.outgoing,u.triangle,self_mem_nhdsWithin] with U hu ht hU
  filter_upwards [Bridge.aligned r.ray.toRay r.ray.gap hu.1 he hc] with v hv
  obtain ⟨g,hg⟩ := hv
  exact u.landing hU hn hu.2.1 hu.2.2.1 hu.2.2.2 g hg ht

end CrossZero.UpperArc.Pole.Branch
