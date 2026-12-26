module

public import CrossZero.TriangleExit

@[expose] public section

/-! Recover a smooth positive transverse factor for passage
from the saddle exit u=U to the lower section. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak.Frame
open Horizontal
variable {a c U v : ℝ} {e : Cap c a} {K : Set BasePoint} {n : ℕ} (u : Frame e)
  {b : Chart K (n+1)}

structure Landing (b : Chart K (n+1)) (U v : ℝ) where
  L : Family → ℝ
  smooth : ContDiffAt ℝ 10 L (ref a,0)
  value : L (ref a,0) = pos (-a)
  positive : 0 < Saddle.lastD L (ref a,0)
  aligned : ∀ᶠ x in 𝓝 (baseInfo a), Triangle.On c x.1 x.2 → L (x.1,0) = x.2.2.2
  move : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m →
    Above (x.1.actual c).field (original (c*x.1.m) (u.out U x)) (b.read c x.1 (x.1.m*L x) v)

def launch (U : ℝ) (x : Family) : Bridge.Launch := (x.1,u.out U x)

lemma landing (hn : 8 ≤ n) (hc : ContDiffAt ℝ 16 (u.out U) (ref a,0))
    (he : u.out U (ref a,0) = line (-1) (pos (-a)) (u.startHeight U))
    (hoff : ∀ᶠ w in 𝓝 (0:ℝ), off (-1) (pos (-a)) (u.out U (ref a,w)) = w)
    (g : Bridge.Passage b c v a (-1) (pos (-a)) (u.startHeight U)) (hg : Bridge.Aligned g)
    (ha : ∀ᶠ x in 𝓝 (baseInfo a), Triangle.On c x.1 x.2 →
      barrier x.2.1 x.2.2.2 (u.out U (x.1,0)) = 0) :
    Nonempty (u.Landing b U v) := by
  have h₀ : u.launch U (ref a,0) = Bridge.init a (-1) (pos (-a)) (u.startHeight U) :=
    Prod.ext rfl he
  have hl : ContDiffAt ℝ 16 (u.launch U) (ref a,0) := contDiffAt_fst.prodMk hc
  have hs := g.smooth
  have hm := g.moves
  rw [← h₀] at hs hm
  let L := g.L ∘ u.launch U
  have ht : Tendsto (fun x : Triangle.Info => (u.launch U (x.1,0),x.2)) (𝓝 (baseInfo a))
      (𝓝 (Bridge.init a (-1) (pos (-a)) (u.startHeight U),(-1,-a,pos (-a)))) := by
    rw [← h₀]
    exact (hl.continuousAt.tendsto.comp
      (show Tendsto (fun x : Triangle.Info => (x.1,(0:ℝ))) (𝓝 (baseInfo a)) (𝓝 (ref a,0)) from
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
  have hv := ((hasDerivAt_id' (0:ℝ)).mul hd.hasDerivAt).const_add (pos (-a))
  have hh : HasDerivAt (fun w => L (ref a,w)) (A (m 0)) 0 := by
    apply (hv.congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [hc'.continuousAt.eventually hf,hoff] with w hw hw'
    change g.L (atLimit a (-1),m w) = pos (-a)+w*A (m w)
    rw [hw,show off (-1) (pos (-a)) (m w) = w from hw']
  exact hh.deriv.trans_gt hp

theorem landings (hn : 8 ≤ n) (hc : 0 < c)
    (he : Section.near b c (ref a) (line (-1) (pos (-a)) 0)) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (u.Landing b U v) := by
  have hp : 0 < 2*pos (-a)+a := by linarith [gap_eq a,pos_pos a,pos_pos (-a)]
  filter_upwards [u.section_offset,u.out_c.filter_mono nhdsWithin_le_nhds,
    (u.triangle hc).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with U hu hs ht hU
  filter_upwards [Bridge.aligned (ray a) hp hu.1 he hc] with v hv
  obtain ⟨g,hg⟩ := hv
  exact u.landing hn hs hu.2.1 hu.2.2 g hg (ht.mono fun _ h => h hU)

end CrossZero.UpperArc.Peak.Frame
