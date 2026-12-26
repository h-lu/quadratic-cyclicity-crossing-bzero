module

public import CrossZero.PeakRemainder

@[expose] public section

/-! One scale controls the three asymmetric coordinates. Division
in this scale retains smooth dependence on the ramified time. -/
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

variable {ρ : ι → ℝ} {j r : ℝ}

structure Ratios (F : Filter ι) (Z : ι → Zoom) (ρ : ι → ℝ) (p : Settings) (j r : ℝ) : Prop where
  lim : Tendsto Z F (𝓝 (0,p,0))
  force : p.k = -1
  drift : p.δ = 0
  base : p.a = j*r
  positive : ∀ᶠ i in F, 0 < ρ i
  scale : Tendsto ρ F (𝓝 r)
  tilt : Tendsto (fun i => (Z i).2.1.a/ρ i) F (𝓝 j)
  slow : ∃ β, Tendsto (fun i => (Z i).2.1.b/ρ i) F (𝓝 β)
  small : Tendsto (fun i => (Z i).2.1.δ/ρ i) F (𝓝 0)

def twist (z : Zoom) (u : ℝ) : Zoom :=
  (z.1,((z.2.1.m,z.2.1.a*u),(z.2.1.k,z.2.1.b*u),(z.2.1.g,z.2.1.δ*u)),z.2.2)

def untwist (z : Zoom) (u : ℝ) : Zoom :=
  (z.1,((z.2.1.m,z.2.1.a/u),(z.2.1.k,z.2.1.b/u),(z.2.1.g,z.2.1.δ/u)),z.2.2)

lemma twist_zero (z : Zoom) : revZ (twist z 0) = twist z 0 :=
  revZ_fixed (mul_zero _) (mul_zero _) (mul_zero _)

lemma twist_cancel (z : Zoom) {u : ℝ} (hu : u ≠ 0) : twist (untwist z u) u = z := by
  simp only [twist,untwist,Settings.m,Settings.a,Settings.k,Settings.b,Settings.g,Settings.δ,
    div_mul_cancel₀ _ hu]

@[fun_prop] lemma twist_c {n : ℕ∞ω} : ContDiff ℝ n (fun x : Zoom × ℝ => twist x.1 x.2) := by
  unfold twist Settings.m Settings.k Settings.b Settings.g Settings.a Settings.δ;fun_prop

def Divided (F : Filter ι) (Z : ι → Zoom) (ρ : ι → ℝ) (D : Zoom → ℝ) :=
  ∃ q : ι → ℝ → ℝ, (∃ l, Lift F 2 q l) ∧
    ∀ᶠ i in F, ∀ t, D (atTime (Z i) t) = ρ i*q i t

namespace Ratios
variable (s : Ratios F Z ρ p j r)
include s

lemma untwist_limit [NeBot F] :
    ∃ q, Tendsto (fun i => untwist (Z i) (ρ i)) F (𝓝 q) ∧ twist q r = (0,p,0) := by
  obtain ⟨β,hβ⟩ := s.slow
  have hm : Tendsto (fun i => (Z i).2.1.m) F (𝓝 p.m) :=
    continuousAt_snd.fst.fst.fst.tendsto.comp s.lim
  have hk : Tendsto (fun i => (Z i).2.1.k) F (𝓝 p.k) :=
    continuousAt_snd.fst.snd.fst.fst.tendsto.comp s.lim
  have hg : Tendsto (fun i => (Z i).2.1.g) F (𝓝 p.g) :=
    continuousAt_snd.fst.snd.snd.fst.tendsto.comp s.lim
  let q : Zoom := (0,((p.m,j),(p.k,β),(p.g,0)),0)
  have h : Tendsto (fun i => untwist (Z i) (ρ i)) F (𝓝 q) :=
    (continuousAt_fst.tendsto.comp s.lim).prodMk_nhds
      (((hm.prodMk_nhds s.tilt).prodMk_nhds ((hk.prodMk_nhds hβ).prodMk_nhds
        (hg.prodMk_nhds s.small))).prodMk_nhds (continuousAt_snd.snd.tendsto.comp s.lim))
  refine ⟨q,h,tendsto_nhds_unique (((twist_c (n := 1)).continuous.tendsto (q,r)).comp
    (h.prodMk_nhds s.scale)) (s.lim.congr' ?_)⟩
  filter_upwards [s.positive] with i hi
  exact (twist_cancel (Z i) hi.ne').symm

lemma divide [NeBot F] {D : Zoom → ℝ} (hc : ContDiffAt ℝ 6 D (0,p,0))
    (hz : p.a = 0 → ∀ z, revZ z = z → D z = 0) : Divided F Z ρ D := by
  by_cases hr : r = 0
  · subst r
    obtain ⟨q,hq,he⟩ := s.untwist_limit
    let R (x : Zoom × ℝ) := D (twist x.1 x.2)
    have h₁ : ContDiffAt ℝ 6 R (q,0) := by
      rw [← he] at hc
      exact hc.comp _ (f := fun x : Zoom × ℝ => twist x.1 x.2) twist_c.contDiffAt
    have h₂ := Fiber.divide_smooth_zero (n := 4) h₁
    let L (x : (Zoom × ℝ) × ℝ) := (atTime x.1.1 x.2,x.1.2)
    have hL : ContDiffAt ℝ 2 L ((q,0),0) := by unfold L atTime;fun_prop
    have he' : L ((q,0),0) = (q,0) := by
      have ht : q.2.2 = 0 := congrArg (fun z : Zoom => z.2.2) he
      simp [L,atTime,← ht]
    have h₃ : ContDiffAt ℝ 2 (Fiber.divide R ∘ L) ((q,0),0) := by
      have hh : ContDiffAt ℝ 2 (Fiber.divide R) (L ((q,0),0)) := by
        rw [he'];exact h₂.of_le (by norm_num)
      exact hh.comp _ hL
    refine ⟨fun i t => Fiber.divide R (atTime (untwist (Z i) (ρ i)) t,ρ i),
      ⟨_,Lift.mk (hq.prodMk_nhds s.scale) h₃⟩,?_⟩
    filter_upwards [s.positive] with i hi t
    let y := atTime (untwist (Z i) (ρ i)) t
    have hm : twist y (ρ i) = atTime (Z i) t :=
      congrArg (fun z => atTime z t) (twist_cancel (Z i) hi.ne')
    have hs := Fiber.divide_mul R (y,ρ i)
    have ha : p.a = 0 := s.base.trans (mul_zero _)
    simp only [R,hm,hz ha _ (twist_zero y),_root_.sub_zero] at hs
    exact hs.symm
  have h := lift_time (z := (0,p,0)) (P := D) s.lim (hc.of_le (by norm_num))
  refine ⟨_,⟨_,h.div (Lift.of_limit s.scale) hr⟩,?_⟩
  filter_upwards [s.positive] with i hi t
  exact (mul_div_cancel₀ _ hi.ne').symm

end Ratios
end CrossZero.UpperArc.Peak
