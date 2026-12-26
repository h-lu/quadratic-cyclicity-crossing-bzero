module

public import CrossZero.BaseLinear
public import CrossZero.TwoProjected

@[expose] public section

/-! One simple closing turn with no exception on either centre locus. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed
open Melnikov.Base

lemma persist_pair {M R : ℝ} {p : Params} (h : M ≤ R) (hr : p.RegularB M R)
    (hs : p.f M * p.f R < 0) :
    ∀ᶠ v in 𝓝 p, v.RegularB M R ∧ v.f M * v.f R < 0 := by
  have he (q : ℝ) (hq : q ∈ Icc M R) : ContinuousAt (fun z : Params => z.f q) p :=
    (hr q hq).1.f_joint_smooth.continuousAt.comp (x := p)
      (f := fun z : Params => (z,q)) (continuousAt_id.prodMk_nhds continuousAt_const)
  exact hr.eventually.and (((he _ (left_mem_Icc.mpr h)).mul
    (he _ (right_mem_Icc.mpr h))).eventually (gt_mem_nhds hs))

theorem one_shot {M : ℝ} (hM : 64 ≤ M) {P : Params → Prop}
    (hp : ∀ᶠ p in 𝓝 (0:Params), P p) :
    ∀ᶠ x : Space in 𝓝 0, ∃ b δ : ℝ, P (chosen x b δ) ∧
      (chosen x b δ).SimpleShots 1 M ∧ 0 < b ∧ 0 < δ := by
  obtain ⟨D,R,hr,hd,hs⟩ := one_change hM
  have ht : Tendsto (line D) (𝓝[>] 0) (𝓝 0) := by
    simpa only [line_zero] using ((line_cont D).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hz,hu,hp'⟩ := (hpos.and (hs.and
    ((ht.eventually (Melnikov.zero_regularB (r := R) hM).eventually).and
      (ht.eventually (eventually_eventually_nhds.mpr hp))))).exists
  have ht' : Tendsto (fun x => chosen x a (a*D)) (𝓝 0) (𝓝 (line D a)) :=
    (show Continuous (fun x => chosen x a (a*D)) by unfold chosen; fun_prop).tendsto 0
  filter_upwards [ht'.eventually (persist_pair hr.le hu hz),
    ht'.eventually (eventually_eventually_nhds.mpr hp')] with x hx he
  let p := chosen x a (a*D)
  have hv : ∀ᶠ b in 𝓝 p.b, P (p.withB b) ∧ 0 < b :=
    ((Params.withB_cont p).continuousAt.eventually he).and (lt_mem_nhds ha)
  have hi : ∀ i j : Fin 1, i < j → R ≤ M := fun i j hij =>
    False.elim (hij.ne (Subsingleton.elim _ _))
  obtain ⟨b,hb,hp'',hb'⟩ := ((Params.regularize (m := 1) (L := fun _ => M)
    (R := fun _ => R) (p := p) (M := M) (fun _ => ⟨le_rfl,hr,hx⟩) hi).and_eventually hv).exists
  exact ⟨b,a*D,hp'',hb,hb',mul_pos ha hd⟩

def guaranteed (x : Space) : ℕ :=
  if x.2.2 ≠ 0 ∧ x.1 ≠ Bstar x.2.1 then 2 else 1

theorem finite_shots {M : ℝ} (hM : 64 ≤ M) {P : Params → Prop}
    (hp : ∀ᶠ p in 𝓝 (0:Params), P p) :
    ∀ᶠ x : Space in 𝓝 0, ∃ b δ : ℝ, P (chosen x b δ) ∧
      (chosen x b δ).SimpleShots (guaranteed x) M ∧ δ ≠ 0 := by
  filter_upwards [one_shot hM hp,two_shots hM hp] with x h₁ h₂
  unfold guaranteed
  split
  · next h =>
      obtain ⟨b,δ,hp',hs,hd⟩ := h₂ h.1 h.2
      exact ⟨b,δ,hp',hs,right_ne_zero_of_mul hd.ne'⟩
  obtain ⟨b,δ,hp',hs,_,hd⟩ := h₁
  exact ⟨b,δ,hp',hs,hd.ne'⟩

end CrossZero.Mixed
