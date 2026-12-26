module

public import CrossZero.EulerProfile

@[expose] public section

/-! Blow up the origin by the slope of an invariant curve. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval ContDiff
namespace CrossZero.Saddle

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {n : ℕ} {p : P}

omit [CompleteSpace P] in
lemma partial_last {g : P × ℝ → ℝ} {x : P × ℝ} (hn : 1 ≤ n)
    (hg : ContDiffAt ℝ n g x) :
    HasDerivAt (fun t => g (x.1,t)) (deriv (fun t => g (x.1,t)) x.2) x.2 := by
  have hn' : (1:ℕ∞ω) ≤ n := by exact_mod_cast hn
  exact ((hg.differentiableAt (zero_lt_one.trans_le hn').ne').comp x.2
    (f := fun t => (x.1,t)) (by fun_prop)).hasDerivAt

/-- For w' = w U and z' = w V along the line z = w m, find a
graph z = w g(p,w) tangent to slope s. The slope ratio at w = 0
has nonpositive derivative, as at either branch of a saddle. -/
theorem invariant_slope (hn : 1 ≤ n) {U V : P × ℝ × ℝ → ℝ}
    {s a : ℝ} (ha : 0 ≤ a)
    (hu : ContDiffAt ℝ n U (p,0,s)) (hv : ContDiffAt ℝ n V (p,0,s))
    (hne : U (p,0,s) ≠ 0) (he : V (p,0,s) = s * U (p,0,s))
    (hd : HasDerivAt (fun m => V (p,0,m) / U (p,0,m)) (-a) s) :
    ∃ g : P × ℝ → ℝ, g (p,0) = s ∧ ContDiffAt ℝ n g (p,0) ∧
      (∀ᶠ x in 𝓝 (p,(0:ℝ)), (∀ t : I, V (x.1,x.2*(t:ℝ),s) =
        s * U (x.1,x.2*(t:ℝ),s)) → g x = s) ∧
      ∀ᶠ x in 𝓝 (p,(0:ℝ)), deriv (fun w => w*g (x.1,w)) x.2 *
        U (x.1,x.2,g x) = V (x.1,x.2,g x) := by
  let shift : P × ℝ × ℝ → P × ℝ × ℝ := fun x => (x.1,x.2.1,s+x.2.2)
  let f : P × ℝ × ℝ → ℝ := fun x => V (shift x) / U (shift x) - s + a*x.2.2
  have hes : shift (p,0,0) = (p,0,s) := by simp [shift]
  have hc : ContDiffAt ℝ n f (p,0,0) := by
    have hq := hv.div hu hne
    rw [← hes] at hq
    exact ((hq.comp _ (show ContDiffAt ℝ n shift (p,0,0) by unfold shift; fun_prop)).sub
      contDiffAt_const).add (by fun_prop)
  have hf : f (p,0,0) = 0 := by simp [f,hes,he,hne]
  have hD : HasDerivAt (fun z => f (p,0,z)) 0 0 := by
    have hd' : HasDerivAt (fun m => V (p,0,m) / U (p,0,m)) (-a) (s+0) := by
      rw [add_zero]; exact hd
    simpa [f, shift, Function.comp_def] using!
      ((hd'.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add s)).sub_const s).add
        ((hasDerivAt_id' (0:ℝ)).const_mul a)
  obtain ⟨m,h0,hm,hz,hg⟩ := profile hn hc hf hD ha
  let g := fun x => s + m x
  have eg : g (p,0) = s := by simp [g,h0]
  have hcg : ContDiffAt ℝ n g (p,0) := contDiffAt_const.add hm
  refine ⟨g,eg,hcg,?_,?_⟩
  · have hh : ∀ᶠ x in 𝓝 (p,(0:ℝ)), ∀ t : I, U (x.1,x.2*(t:ℝ),s) ≠ 0 := by
      suffices ∀ᶠ x in 𝓝 (p,(0:ℝ)), ∀ t : I, t ∈ univ → U (x.1,x.2*(t:ℝ),s) ≠ 0 by simpa using this
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro t _
      have ht : ContinuousAt (fun x : (P × ℝ) × I => (x.1.1,x.1.2*(x.2:ℝ),s))
          ((p,0),t) := by fun_prop
      exact ht.eventually (by simpa using hu.continuousAt.eventually_ne hne)
    filter_upwards [hh,hz] with x hx h' h
    have heq : m x = 0 := h' fun t => by
      simp [f,shift,h t,hx t]
    simp [g,heq]
  · have ht : Tendsto (fun x : P × ℝ => (x.1,x.2,g x)) (𝓝 (p,0)) (𝓝 (p,0,s)) := by
      rw [← eg]
      exact continuousAt_fst.prodMk (continuousAt_snd.prodMk hcg.continuousAt)
    filter_upwards [hg,hm.eventually (by simp),ht.eventually (hu.continuousAt.eventually_ne hne)]
      with x hx hm' hu'
    have h := (hasDerivAt_id' x.2).mul ((partial_last hn hm').const_add s)
    change (a+1)*m x + x.2 * deriv (fun w => m (x.1,w)) x.2 =
        V (x.1,x.2,g x) / U (x.1,x.2,g x) - s + a * m x at hx
    have heq : deriv (fun w => w*g (x.1,w)) x.2 =
        V (x.1,x.2,g x) / U (x.1,x.2,g x) := h.deriv.trans (by linarith)
    rw [heq, div_mul_cancel₀ _ hu']

end CrossZero.Saddle
