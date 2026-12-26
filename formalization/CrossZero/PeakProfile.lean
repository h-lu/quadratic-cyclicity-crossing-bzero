module

public import CrossZero.PeakLanding

@[expose] public section

/-! The two regular pieces and the singular transition give a
single positive unit after the same fixed ramification. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak.Frame
open Horizontal
variable {a c U v : ℝ} {e : Cap c a} {u : Frame e} {K : Set BasePoint} {n J : ℕ}
  {b : Chart K (n+1)}

def weight (u : Frame e) (J : ℕ) (x : Family) := (max x.2 0)^((J:ℝ)*u.expo x.1)

lemma weight_c (hn : 30 < (J:ℝ)*u.rate (tip a)) :
    ContDiffAt ℝ 8 (u.weight J) (ref a,0) ∧ u.weight J (ref a,0) = 0 := by
  let f (x : Family) := (x.2,(J:ℝ)*u.expo x.1)
  have hf : ContDiffAt ℝ 8 f (ref a,0) := contDiffAt_snd.prodMk (contDiffAt_const.mul
    ((u.expo_c.of_le (by norm_num : (8:ℕ∞ω) ≤ 15)).comp (ref a,0)
      (f := @Prod.fst Settings ℝ) contDiffAt_fst))
  have he : ((8:ℕ):ℝ) < (f (ref a,0)).2 := by
    change ((8:ℕ):ℝ) < (J:ℝ)*(1+u.rate (tip a))
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) J]
  refine ⟨(Saddle.high_power 8 he).comp _ (f := f) hf,?_⟩
  have hp : 0 < (J:ℝ)*u.expo (ref a) := lt_trans (by norm_num : (0:ℝ)<((8:ℕ):ℝ)) he
  simp [weight,zero_rpow hp.ne']

structure Profile (u : Frame e) (b : Chart K (n+1)) (v : ℝ) (J : ℕ) where
  star : Settings → ℝ
  A : Family → ℝ
  star_c : ContDiffAt ℝ 10 star (ref a)
  star0 : star (ref a) = pos (-a)
  smooth : ContDiffAt ℝ 8 A (ref a,0)
  positive : 0 < A (ref a,0)
  aligned : ∀ᶠ x in 𝓝 (baseInfo a), Triangle.On c x.1 x.2 → star x.1 = x.2.2.2
  flight : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 →
    Above (x.1.actual c).field (turn (e := e) J x)
      (b.read c x.1 (x.1.m*(star x.1+u.weight J x*A x)) v)

theorem combine (t : u.Transit J U) (g : u.Landing b (U^J) v)
    (hn : 30 < (J:ℝ)*u.rate (tip a)) : Nonempty (u.Profile b v J) := by
  obtain ⟨A,he,hc,hA⟩ := Saddle.factor_last (n := 8) g.smooth
  let m (x : Family) := (x.1,u.weight J x*t.A x)
  obtain ⟨hw,h₀⟩ := weight_c hn
  have hm : ContDiffAt ℝ 8 m (ref a,0) := contDiffAt_fst.prodMk (hw.mul t.smooth)
  have hm₀ : m (ref a,0) = (ref a,0) := by simp [m,h₀]
  have ht : Tendsto m (𝓝 (ref a,0)) (𝓝 (ref a,0)) := by
    simpa only [hm₀] using hm.continuousAt.tendsto
  refine ⟨⟨fun p => g.L (p,0),fun x => t.A x*A (m x),?_,g.value,?_,?_,g.aligned,?_⟩⟩
  · exact g.smooth.comp (ref a) (f := fun p => (p,0)) (by fun_prop)
  · rw [← hm₀] at hc
    exact t.smooth.mul ((hc.of_le (by norm_num : (8:ℕ∞ω) ≤ 9)).comp _ (f := m) hm)
  · rw [hm₀];exact mul_pos t.pos (he.trans_gt g.positive)
  filter_upwards [t.fly,ht.eventually g.move,ht.eventually hA] with x h hh h₁ hp hy
  have h₂ : g.L (m x) = g.L (x.1,0)+u.weight J x*(t.A x*A (m x)) := by
    rw [h₁,← mul_assoc]
  have hu := hh hp
  rw [h₂] at hu
  have hs := h hp hy
  rw [show x.2^((J:ℝ)*u.expo x.1) = u.weight J x by rw [weight,max_eq_left hy.le]] at hs
  exact hs.join hu

theorem profile (u : Frame e) (hn : 8 ≤ n) (hc : 0 < c) (hj : 0 < J)
    (hl : 30 < (J:ℝ)*u.rate (tip a))
    (he : Section.near b c (ref a) (line (-1) (pos (-a)) 0)) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (u.Profile b v J) := by
  have hs : Tendsto (fun U : ℝ => U^J) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,by filter_upwards [self_mem_nhdsWithin] with z hz;exact pow_pos (show 0 < z from hz) J⟩
    have hs : ContinuousAt (fun U : ℝ => U^J) 0 := by fun_prop
    simpa [hj.ne'] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) hs)
  obtain ⟨U,⟨t⟩,hg⟩ := ((u.transit hc hj hl).and (hs.eventually (u.landings hn hc he))).exists
  exact hg.mono fun _ h => h.elim fun g => combine t g hl

end CrossZero.UpperArc.Peak.Frame
