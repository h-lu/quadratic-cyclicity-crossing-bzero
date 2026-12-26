module

public import CrossZero.EquatorBounded
public import CrossZero.PeakRelative

@[expose] public section

/-! A divided difference along simultaneous variations of the three
odd coordinates. The normalizing factor is allowed to have either sign. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}
open Peak (twist untwist twist_c twist_zero twist_cancel)
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {ρ : ι → ℝ} {j r β : ℝ}

def large (a β : ℝ) : Settings := ((0,a),(1,β),(1,0))
def ray (j β : ℝ) : Zoom := (0,large j β,0)

lemma twist_ray (j β r : ℝ) : twist (ray j β) r = ray (j*r) (β*r) := by
  simp [twist,ray,large,Settings.δ,Settings.a,Settings.b]

lemma ray_t (hz : Tendsto Z F (𝓝 (ray a G)))
    (ha : Tendsto (fun i => (Z i).2.1.a/ρ i) F (𝓝 j))
    (hb : Tendsto (fun i => (Z i).2.1.b/ρ i) F (𝓝 β))
    (hd : Tendsto (fun i => (Z i).2.1.δ/ρ i) F (𝓝 0)) :
    Tendsto (fun i => untwist (Z i) (ρ i)) F (𝓝 (ray j β)) :=
  hz.fst_nhds.prodMk_nhds (((hz.snd_nhds.fst_nhds.fst_nhds.fst_nhds.prodMk_nhds ha).prodMk_nhds
    ((hz.snd_nhds.fst_nhds.snd_nhds.fst_nhds.fst_nhds.prodMk_nhds hb).prodMk_nhds
      (hz.snd_nhds.fst_nhds.snd_nhds.snd_nhds.fst_nhds.prodMk_nhds hd))).prodMk_nhds
        hz.snd_nhds.snd_nhds)

lemma ray_limit {D : Zoom → ℝ} {C : ℝ → ℝ}
    (ht : Tendsto (fun i => untwist (Z i) (ρ i)) F (𝓝 (ray j β)))
    (hρ : Tendsto ρ F (𝓝 r)) (hp : ∀ᶠ i in F, ρ i ≠ 0)
    (hd : ContDiffAt ℝ 2 D (ray (j*r) (β*r)))
    (hz : r = 0 → ∀ z : Zoom, revZ z = z → D z = 0)
    (hc : ContinuousAt C r) (hf : ∀ᶠ t in 𝓝 r, D (ray (j*t) (β*t)) = t*C t) :
    Tendsto (fun i => D (Z i)/ρ i) F (𝓝 (C r)) := by
  let T (x : Zoom × ℝ) := D (twist x.1 x.2)
  rw [← twist_ray] at hd
  have hh : ContDiffAt ℝ 2 T (ray j β,r) :=
    hd.comp _ (f := fun x : Zoom × ℝ => twist x.1 x.2) twist_c.contDiffAt
  have he : ∀ᶠ t in 𝓝 r, T (ray j β,t) = t*C t := by
    filter_upwards [hf] with t ht'
    simp only [T,twist_ray,ht']
  by_cases hr : r = 0
  · subst r
    have hz' (x : Zoom) : T (x,0) = 0 := hz rfl _ (twist_zero _)
    have hv := (Fiber.divide_smooth_zero (n := 0) hh).continuousAt
    have hl : Tendsto (fun t => Fiber.divide T (ray j β,t)) (𝓝[≠] (0:ℝ)) (𝓝 (C 0)) := by
      apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds he,self_mem_nhdsWithin] with t ht' hn
      have hn' : t ≠ 0 := hn
      simp [Fiber.divide,hn',ht',hz']
    have he' := tendsto_nhds_unique ((hv.comp (f := fun t => (ray j β,t))
      (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds) hl
    rw [← he']
    apply (hv.tendsto.comp (ht.prodMk_nhds hρ)).congr'
    filter_upwards [hp] with i hi
    simp [Fiber.divide,hi,hz',T,twist_cancel _ hi]
  have h := (hh.continuousAt.tendsto.comp (ht.prodMk_nhds hρ)).div hρ hr
  rw [he.self_of_nhds,mul_div_cancel_left₀ _ hr] at h
  apply h.congr'
  filter_upwards [hp] with i hi
  simp only [Pi.div_apply,Function.comp_apply,T,twist_cancel _ hi]

end CrossZero.UpperArc.Equator
