module

public import CrossZero.LineDuration

@[expose] public section

/-! Continue from an open neighborhood of the outgoing line
to the projected horizontal section. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Bridge
open Horizontal Fiber
variable {n : ℕ} {K : Set BasePoint} {a c k l s T v M : ℝ} {b : Chart K (n+1)}

structure Passage (b : Chart K (n+1)) (c v a k l T : ℝ) where
  L : Launch → ℝ
  smooth : ContDiffAt ℝ (n+2:ℕ) L (init a k l T)
  offset : ∃ A : Plane → ℝ, 0 < A (line k l T) ∧ ContDiffAt ℝ (n+1:ℕ) A (line k l T) ∧
    ∀ᶠ z in 𝓝 (line k l T), L (atLimit a k,z) = l+off k l z*A z
  moves : ∀ᶠ x in 𝓝 (init a k l T), 0 < x.1.m →
    Above (x.1.actual c).field (original (c*x.1.m) x.2) (b.read c x.1 (x.1.m*L x) v)

lemma Passage.value (g : Passage b c v a k l T) : g.L (init a k l T) = l := by
  obtain ⟨A,_,_,h⟩ := g.offset
  simpa [init] using h.self_of_nhds

set_option maxHeartbeats 700000 in
theorem Cut.refined (h : Cut b c v a k l T s) (hc : 0 < c) :
    ∃ g : Passage b c v a k l T, ∃ Z : Launch → Plane,
      Tendsto Z (𝓝 (init a k l T)) (𝓝 (rayPoint k l T s)) ∧
      ∀ᶠ x in 𝓝 (init a k l T), g.L x = Section.label b c x.1 (Z x) ∧
        ∃ r w, Arc (rhs c) (domain c) (x.1,r) x.2 w ∧ Z x = w 1 := by
  obtain ⟨τ,hτ,hτc,he⟩ := h.duration
  let r (x : Launch) := (x,τ x)
  let z (x : Launch) := trial c (r x)
  let P := init a k l T
  have hr : ContDiffAt ℝ (n+2:ℕ) r P := contDiffAt_id.prodMk hτc
  have h₀ : r P = (P,s) := Prod.ext rfl hτ
  have hs := h.local_trial
  rw [show (init a k l T,s) = r P from h₀.symm] at hs
  have hz : ContDiffAt ℝ (n+2:ℕ) z P := hs.1.comp _ (f := r) hr
  have hz₀ : z P = rayPoint k l T s := by rw [show z P = trial c (r P) from rfl,h₀];exact h.limit
  have hx : (z P).1 < 0 := by rw [hz₀];exact ray_left h.ray h.reg s
  have ht : Tendsto z (𝓝 P) (𝓝 (rayPoint k l T s)) := by rw [← hz₀];exact hz.continuousAt
  let L (x : Launch) := Section.label b c x.1 (z x)
  refine ⟨⟨L,?_,?_,?_⟩,z,ht,?_⟩
  case refine_4 =>
    filter_upwards [hr.continuousAt.eventually hs.2] with x hx
    exact ⟨rfl,τ x,hx⟩
  · exact (Section.label_c b c P.1 hx).comp P (f := fun x => (x.1,z x)) (contDiffAt_fst.prodMk hz)
  · obtain ⟨A,hp,hA,hf⟩ := h.exact_label
    let j := fun w : Plane => (atLimit a k,w)
    have hj : ContDiff ℝ (n+2:ℕ) j := by unfold j;fun_prop
    have hjt : Tendsto j (𝓝 (line k l T)) (𝓝 P) := hj.continuous.tendsto _
    let F := fun w => Real.exp (-(l*τ (j w)))*A (z (j w))
    refine ⟨F,mul_pos (Real.exp_pos _) (by change 0 < A (z P);rwa [hz₀]),?_,?_⟩
    · rw [← hz₀] at hA
      have htc := hτc.comp (line k l T) (f := j) hj.contDiffAt
      have hzc := hz.comp (line k l T) (f := j) hj.contDiffAt
      exact ((contDiffAt_const.mul (htc.of_le (by exact_mod_cast Nat.le_succ (n+1)))).neg.exp).mul
        (hA.comp _ (f := fun w => z (j w)) (hzc.of_le (by exact_mod_cast Nat.le_succ (n+1))))
    filter_upwards [hjt.eventually (hr.continuousAt.eventually hs.2),(ht.comp hjt).eventually hf]
      with w h' hh
    obtain ⟨f,hw,hw'⟩ := h'
    have hz' : z (j w) = f 1 := hw'
    have hu := arc_off (s := τ (j w)) (z := w) h.ray hw
    change Section.label b c (atLimit a k) (z (j w)) = l+off k l (z (j w))*A (z (j w)) at hh
    change Section.label b c (atLimit a k) (z (j w)) = l+off k l w*F w
    unfold F
    rw [hh,hz',hu,mul_assoc]
  have hi : Tendsto (fun x : Launch => (x.1,z x)) (𝓝 P) (𝓝 (atLimit a k,rayPoint k l T s)) :=
    continuousAt_fst.prodMk_nhds ht
  have hd : 0 < τ P := h.part.1.trans_eq hτ.symm
  filter_upwards [he,hr.continuousAt.eventually hs.2,hi.eventually h.valid,
    hz.continuousAt.fst.eventually (gt_mem_nhds hx),
    hτc.continuousAt.eventually (lt_mem_nhds hd)] with x h₁ h₂ h₃ h₄ h₅ hm
  obtain ⟨f,hf,hf'⟩ := h₂
  have hm' := actual (p := x.1) (s := τ x) hc hm h₅ hf
  have hread := Section.read b hc hm h₄ h₃
  change Section.normal b c x.1 (z x) = v at h₁
  rw [h₁] at hread
  change z x = f 1 at hf'
  rw [← hf'] at hm'
  unfold L
  rw [hread]
  exact hm'

theorem Cut.passage (h : Cut b c v a k l T s) (hc : 0 < c) : Nonempty (Passage b c v a k l T) :=
  ⟨(h.refined hc).choose⟩

theorem passages (b : Chart (outer M) (n+1)) (hM : 1 ≤ M) (hp : ‖atLimit a k‖ < M)
    (h : Ray a k l) (ht : Regular k T) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (Passage b c v a k l T) := by
  filter_upwards [Section.at_line_end b hM hp h.pos,self_mem_nhdsWithin] with c he hc
  exact (cuts h ht he).mono fun _ hv => hv.choose_spec.passage hc

end CrossZero.UpperArc.Bridge
