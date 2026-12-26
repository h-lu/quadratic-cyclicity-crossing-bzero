module

public import CrossZero.MovingPrimitive

@[expose] public section

/-! A finite (ordinary) foot has positive limiting quadratic on
the full half-line beyond it. Compactification gives a uniform
quadratic lower bound for nearby parameters and feet. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
open Saddle
variable {r t y ρ : ℝ} {p : Settings}

def Ordinary (p : Settings) (y : ℝ) :=
  0 < y ∧ ∀ s ∈ Icc (0:ℝ) (1/y), 0 < dual p s

lemma dual_inv (p : Settings) (ht : 0 < t) :
    dual p (1/t) = quadratic p t / t^2 := by
  simpa [Settings.stretch,quadratic] using dual_eq p 1 ht

lemma ordinary_iff (p : Settings) (y : ℝ) : Ordinary p y ↔
    0 < y ∧ ∀ t ≥ y, 0 < quadratic p t := by
  constructor
  · rintro ⟨hy,h⟩
    refine ⟨hy,fun t ht => ?_⟩
    have ht' := hy.trans_le ht
    have hh := h (1/t) ⟨by positivity,one_div_le_one_div_of_le hy ht⟩
    rw [dual_inv p ht'] at hh
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos ht')).mp hh
  · rintro ⟨hy,h⟩
    refine ⟨hy,fun s hs => ?_⟩
    rcases hs.1.eq_or_lt with h0|h0
    · rw [← h0];simp [dual]
    have hh : y ≤ 1/s := (le_div_iff₀ h0).mpr (by
      rw [mul_comm];exact (le_div_iff₀ hy).mp hs.2)
    have hx := dual_inv p (show 0 < 1/s by positivity)
    rw [one_div_one_div] at hx
    rw [hx]
    exact div_pos (h _ hh) (by positivity)

lemma initial_c (n : ℕ) (ht : 0 ≤ t) (hp : ∀ s ∈ Icc (0:ℝ) t, 0 < dual p s) :
    ContDiffAt ℝ n (fun x : Foot => initial x.1 x.2) (p,t) := by
  apply primitive_local (g := fun x : Foot => inverseRate x.1 x.2)
  rw [uIcc_of_le ht]
  intro s hs
  exact contDiffAt_snd.div (show ContDiffAt ℝ n (fun x : Foot => dual x.1 x.2) (p,s) by
    unfold dual Settings.b Settings.g;fun_prop) (hp _ hs).ne'

lemma initial_zero_c (n : ℕ) (p : Settings) :
    ContDiffAt ℝ n (fun x : Foot => initial x.1 x.2) (p,0) :=
  initial_c n le_rfl (by simp [dual])

def ordinaryValue (x : Foot) := initial x.1 (1/x.2)

lemma Ordinary.smooth (h : Ordinary p y) (n : ℕ) :
    ContDiffAt ℝ n ordinaryValue (p,y) :=
  (initial_c n (one_div_nonneg.mpr h.1.le) h.2).comp (p,y)
    (f := fun x : Foot => (x.1,1/x.2))
    (contDiffAt_fst.prodMk (contDiffAt_const.div contDiffAt_snd h.1.ne'))

def Strong (ρ : ℝ) (p : Settings) (y : ℝ) :=
  0 < y ∧ ∀ s ∈ Icc (0:ℝ) (1/y), ρ*(1+s^2) < dual p s

lemma Strong.ordinary (h : Strong ρ p y) (hρ : 0 < ρ) : Ordinary p y :=
  ⟨h.1,fun s hs => lt_trans (by positivity) (h.2 s hs)⟩

lemma Strong.lower (h : Strong ρ p y) (hr : 0 < r) :
    Lower r ρ (p.stretch r) (r*y) := by
  intro u hu
  have hy := h.1
  have h0 := (mul_pos hr hy).trans_le hu.1
  have hh := h.2 (r/u) ⟨by positivity,(div_le_div_iff₀ h0 hy).mpr
    (by simpa using hu.1)⟩
  rw [dual_eq p r h0] at hh
  field_simp at hh
  exact le_of_lt (by linarith)

lemma Ordinary.strong (h : Ordinary p y) : ∃ ρ > 0,
    ∀ᶠ x : Foot in 𝓝 (p,y), Strong ρ x.1 x.2 := by
  have hy := h.1
  let f (x : ℝ × Foot) (s : ℝ) := dual x.2.1 (s/x.2.2) - x.1*(1+(s/x.2.2)^2)
  have hh : ∀ᶠ x in 𝓝 ((0:ℝ),p,y), ∀ s ∈ Icc (0:ℝ) 1, 0 < f x s := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have ht : s/y ∈ Icc (0:ℝ) (1/y) :=
      ⟨div_nonneg hs.1 hy.le,div_le_div_of_nonneg_right hs.2 hy.le⟩
    have hc : ContinuousAt (fun z : (ℝ × Foot) × ℝ => f z.1 z.2) ((0,p,y),s) := by
      unfold f dual Settings.b Settings.g
      fun_prop (disch := exact hy.ne')
    exact hc.eventually (lt_mem_nhds (by simpa [f] using h.2 _ ht))
  have t : Tendsto (fun ρ : ℝ => (ρ,p,y)) (𝓝[>] (0:ℝ)) (𝓝 (0,p,y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨ρ,hρ,he⟩ := ((show ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ from self_mem_nhdsWithin).and
    (t.eventually (eventually_eventually_nhds.mpr hh))).exists
  refine ⟨ρ,hρ,?_⟩
  have hc : ContinuousAt (fun x : Foot => (ρ,x)) (p,y) := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually he,continuousAt_snd.eventually (lt_mem_nhds hy)] with x hx hx'
  refine ⟨hx',fun s hs => ?_⟩
  have h' := hx (s*x.2) ⟨mul_nonneg hs.1 hx'.le,(le_div_iff₀ hx').mp hs.2⟩
  simpa only [f,mul_div_cancel_right₀ _ hx'.ne',sub_pos] using h'

end CrossZero.Horizontal
