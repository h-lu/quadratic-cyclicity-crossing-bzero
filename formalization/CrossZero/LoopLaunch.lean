module

public import CrossZero.LoopCover

@[expose] public section

/-! Use the same entry as a true turning point. The statement
keeps both the outgoing section and the shrinking width of the
whole incoming segment. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
namespace CrossZero.UpperArc.Peak.Frame
open Horizontal Transition
variable {a c U ε : ℝ} {e : Cap c a} {p : Settings} {J : ℕ}
    {x : Family} (u : Frame e)

open Real

structure Launch (J : ℕ) (U : ℝ) where
  incoming : Family → Node
  outgoing : Family → ℝ
  at_axis : ∀ᶠ p in 𝓝 (ref a),
    Tendsto incoming (𝓝 (p,0)) (𝓝 (p,0,0)) ∧ Tendsto outgoing (𝓝 (p,0)) (𝓝 0)
  transit : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 →
    ∃ S, AboveTrace (x.1.actual c).field (turn (e := e) J x)
      (u.state (x.1,U,outgoing x)) S ∧ u.Passage x.1 U (incoming x).2.1 (incoming x).2.2 S
  fixed : ∀ x, (incoming x).1 = x.1

theorem launches (hc : 0 < c) (hj : 0 < J) (hn : 30 < (J:ℝ)*u.rate (tip a)) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), Nonempty (u.Launch J (U^J)) := by
  obtain ⟨v⟩ := u.entry hj
  have hl := Ramified.law (p := ref a)
    (u.rate_c.of_le (by norm_num : (11:ℕ∞ω) ≤ 15)) hj hn (u.safe hc)
  filter_upwards [hl] with U h
  obtain ⟨C,hC,_,hf⟩ := h
  let i := Ramified.raise J ∘ v.data
  let o := fun x => u.weight J x*v.factor C x
  refine ⟨⟨i,o,?_,?_,fun _ => rfl⟩⟩
  · have hi : ContDiffAt ℝ 15 i (ref a,0) :=
      (Ramified.raise_c J).contDiffAt.comp _ v.data_c
    have ho : ContDiffAt ℝ 8 o (ref a,0) := (weight_c hn).1.mul (v.factor_c hj hC)
    have ht : Tendsto (fun p => (p,(0:ℝ))) (𝓝 (ref a)) (𝓝 (ref a,0)) :=
      continuousAt_id.prodMk continuousAt_const
    have hp : 0 < (J:ℝ)*u.expo (ref a) := by
      change 0 < (J:ℝ)*(1+u.rate (tip a))
      linarith [Nat.cast_nonneg (α := ℝ) J]
    filter_upwards [ht.eventually (hi.eventually (by simp)),ht.eventually (ho.eventually (by simp)),
      (continuousAt_const.mul u.expo_c.continuousAt).eventually (lt_mem_nhds hp)]
      with p h₁ h₂ h₃
    have h₁' : i (p,0) = (p,0,0) := by simp [i,Entry.data,Ramified.raise,hj.ne']
    change 0 < (J:ℝ)*u.expo p at h₃
    have h₂' : o (p,0) = 0 := by simp [o,weight,zero_rpow h₃.ne']
    exact ⟨h₁' ▸ h₁.continuousAt.tendsto,by simpa only [h₂'] using h₂.continuousAt.tendsto⟩
  filter_upwards [(v.data_t hj).eventually hf,v.rc.continuousAt.eventually (lt_mem_nhds v.rp),
    v.wc.continuousAt.eventually (lt_mem_nhds v.wp),v.spec,u.turn_lift hc hj]
    with x hx hr hw he ht hm hy
  have h' : Ramified.Flight u.rate u.Safe x.1 ((v.data x).2.1^J,(v.data x).2.2)
      (U^J,(v.data x).2.2*(v.data x).2.1^((J:ℝ)*u.rate (x.1,0,0))*C (v.data x)) :=
    hx (mul_pos hy hr) (mul_pos (pow_pos hy J) hw)
  rw [v.factor_eq hy hr,show x.2^((J:ℝ)*u.expo x.1) = u.weight J x by
    rw [weight,max_eq_left hy.le]] at h'
  rw [← ht hm,he]
  exact passage_of_flight hc hm h'

end CrossZero.UpperArc.Peak.Frame
