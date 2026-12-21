import Target

private def digitColor (i j : ZMod 4) : ℕ :=
  (![![0, 2, 2, 2], ![2, 1, 1, 0], ![2, 0, 1, 0], ![2, 0, 1, 1]] :
    Fin 4 → Fin 4 → ℕ) i j

private theorem digitColor_lt (i j : ZMod 4) : digitColor i j < 3 := by
  decide +revert

private theorem digitColor_rotation :
    ∀ x y a b : ZMod 4,
      digitColor x y = digitColor (x + a) (y + b) →
      digitColor x y = digitColor (x - b) (y + a + b) →
      a = 0 ∧ b = 0 := by decide

private def layeredColor : ℕ → ℤ → ℤ → ℕ
  | 0, _, _ => 0
  | depth + 1, x, y =>
      digitColor (x : ZMod 4) (y : ZMod 4) + 3 * layeredColor depth (x / 4) (y / 4)

private theorem layeredColor_lt (depth : ℕ) (x y : ℤ) :
    layeredColor depth x y < 3 ^ depth := by
  induction depth generalizing x y with
  | zero => simp [layeredColor]
  | succ depth ih =>
    simp only [layeredColor, pow_succ]
    have hd := digitColor_lt (x : ZMod 4) (y : ZMod 4)
    have ht := ih (x / 4) (y / 4)
    omega

private theorem layeredColor_rotation (depth : ℕ) (x y a b : ℤ)
    (ha : -((4 : ℤ) ^ depth) < a ∧ a < (4 : ℤ) ^ depth)
    (hb : -((4 : ℤ) ^ depth) < b ∧ b < (4 : ℤ) ^ depth)
    (h₁ : layeredColor depth x y = layeredColor depth (x + a) (y + b))
    (h₂ : layeredColor depth x y = layeredColor depth (x - b) (y + a + b)) :
    a = 0 ∧ b = 0 := by
  induction depth generalizing x y a b with
  | zero =>
    simp only [pow_zero] at ha hb
    omega
  | succ depth ih =>
    simp only [layeredColor] at h₁ h₂
    rcases ha with ⟨ha₁, ha₂⟩
    rcases hb with ⟨hb₁, hb₂⟩
    simp only [pow_succ] at ha₁ ha₂ hb₁ hb₂
    have hxy := digitColor_lt (x : ZMod 4) (y : ZMod 4)
    have hq := digitColor_lt ((x + a : ℤ) : ZMod 4) ((y + b : ℤ) : ZMod 4)
    have hr := digitColor_lt ((x - b : ℤ) : ZMod 4) ((y + a + b : ℤ) : ZMod 4)
    have hqDigit : digitColor (x : ZMod 4) (y : ZMod 4) =
        digitColor ((x + a : ℤ) : ZMod 4) ((y + b : ℤ) : ZMod 4) := by omega
    have hrDigit : digitColor (x : ZMod 4) (y : ZMod 4) =
        digitColor ((x - b : ℤ) : ZMod 4) ((y + a + b : ℤ) : ZMod 4) := by omega
    have hab : (a : ZMod 4) = 0 ∧ (b : ZMod 4) = 0 := by
      apply digitColor_rotation (x : ZMod 4) (y : ZMod 4)
      · simpa only [Int.cast_add] using hqDigit
      · simpa only [Int.cast_sub, Int.cast_add] using hrDigit
    have hmoda : a % 4 = 0 := by
      have h : (4 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).mp hab.1
      omega
    have hmodb : b % 4 = 0 := by
      have h : (4 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 4).mp hab.2
      omega
    have hqTail : layeredColor depth (x / 4) (y / 4) =
        layeredColor depth ((x + a) / 4) ((y + b) / 4) := by omega
    have hrTail : layeredColor depth (x / 4) (y / 4) =
        layeredColor depth ((x - b) / 4) ((y + a + b) / 4) := by omega
    have hqa : (x + a) / 4 = x / 4 + a / 4 := by omega
    have hqb : (y + b) / 4 = y / 4 + b / 4 := by omega
    have hra : (x - b) / 4 = x / 4 - b / 4 := by omega
    have hrb : (y + a + b) / 4 = y / 4 + a / 4 + b / 4 := by omega
    rw [hqa, hqb] at hqTail
    rw [hra, hrb] at hrTail
    obtain ⟨haZero, hbZero⟩ := ih (x / 4) (y / 4) (a / 4) (b / 4)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hqTail hrTail
    omega

private def latticeNorm (a b : ℤ) : ℤ :=
  a ^ 2 + a * b + b ^ 2

private def squaredDistance (p q : ℕ × ℕ) : ℤ :=
  latticeNorm ((p.1 : ℤ) - q.1) ((p.2 : ℤ) - q.2)

private theorem squaredDistance_reverse (p q : ℕ × ℕ) :
    squaredDistance p q = latticeNorm ((q.1 : ℤ) - p.1) ((q.2 : ℤ) - p.2) := by
  unfold squaredDistance latticeNorm
  ring

private theorem lattice_det (a b c d : ℤ)
    (h₁ : latticeNorm c d = latticeNorm a b)
    (h₂ : latticeNorm (c - a) (d - b) = latticeNorm a b) :
    a * d - b * c = latticeNorm a b ∨ a * d - b * c = -latticeNorm a b := by
  let Q := latticeNorm a b
  let K := a * d - b * c
  let S := 2 * a * c + a * d + b * c + 2 * b * d
  have hS : S = Q := by
    dsimp [S, Q]
    unfold latticeNorm at *
    linear_combination h₁ - h₂
  have gram : 4 * Q * latticeNorm c d - S ^ 2 = 3 * K ^ 2 := by
    dsimp [Q, S, K, latticeNorm]
    ring
  rw [h₁, hS] at gram
  have hprod : (K - Q) * (K + Q) = 0 := by nlinarith [gram]
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem lattice_positive_rotation (a b c d : ℤ)
    (h₀ : a ≠ 0 ∨ b ≠ 0)
    (h₁ : latticeNorm c d = latticeNorm a b)
    (h₂ : latticeNorm (c - a) (d - b) = latticeNorm a b)
    (h₃ : a * d - b * c = latticeNorm a b) :
    c = -b ∧ d = a + b := by
  have hn : latticeNorm a b ≠ 0 := by
    intro h
    unfold latticeNorm at h
    rcases h₀ with ha | hb
    · have hp : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg b, sq_nonneg (a + b)]
    · have hp : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg a, sq_nonneg (a + b)]
  have hS : (2 * a + b) * (c + b) + (a + 2 * b) * (d - a - b) = 0 := by
    unfold latticeNorm at *
    linear_combination h₁ - h₂
  have hK : a * (d - a - b) - b * (c + b) = 0 := by
    unfold latticeNorm at *
    linear_combination h₃
  have hc : 2 * latticeNorm a b * (c + b) = 0 := by
    unfold latticeNorm at *
    linear_combination a * hS - (a + 2 * b) * hK
  have hd : 2 * latticeNorm a b * (d - a - b) = 0 := by
    unfold latticeNorm at *
    linear_combination b * hS + (2 * a + b) * hK
  have hden : 2 * latticeNorm a b ≠ 0 := mul_ne_zero (by decide) hn
  have hc0 := (mul_eq_zero.mp hc).resolve_left hden
  have hd0 := (mul_eq_zero.mp hd).resolve_left hden
  omega

private theorem layeredColor_proper (depth : ℕ) (p q r : ℕ × ℕ)
    (hp : p.1 + p.2 < 4 ^ depth)
    (hq : q.1 + q.2 < 4 ^ depth)
    (hr : r.1 + r.2 < 4 ^ depth)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (h₁ : squaredDistance p q = squaredDistance p r)
    (h₂ : squaredDistance p q = squaredDistance q r)
    (h₃ : layeredColor depth p.1 p.2 = layeredColor depth q.1 q.2)
    (h₄ : layeredColor depth p.1 p.2 = layeredColor depth r.1 r.2) : False := by
  let x : ℤ := p.1
  let y : ℤ := p.2
  let a : ℤ := (q.1 : ℤ) - p.1
  let b : ℤ := (q.2 : ℤ) - p.2
  let c : ℤ := (r.1 : ℤ) - p.1
  let d : ℤ := (r.2 : ℤ) - p.2
  have ha₀ : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hpq
    apply Prod.ext
    · have hcoord := h.1
      change (q.1 : ℤ) - p.1 = 0 at hcoord
      omega
    · have hcoord := h.2
      change (q.2 : ℤ) - p.2 = 0 at hcoord
      omega
  have hc₀ : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! h
    apply hpr
    apply Prod.ext
    · have hcoord := h.1
      change (r.1 : ℤ) - p.1 = 0 at hcoord
      omega
    · have hcoord := h.2
      change (r.2 : ℤ) - p.2 = 0 at hcoord
      omega
  have hN₁ : latticeNorm c d = latticeNorm a b := by
    rw [squaredDistance_reverse, squaredDistance_reverse] at h₁
    exact h₁.symm
  have hN₂ : latticeNorm (c - a) (d - b) = latticeNorm a b := by
    rw [squaredDistance_reverse, squaredDistance_reverse] at h₂
    have hca : c - a = (r.1 : ℤ) - q.1 := by dsimp [c, a]; ring
    have hdb : d - b = (r.2 : ℤ) - q.2 := by dsimp [d, b]; ring
    rw [hca, hdb]
    exact h₂.symm
  have qx : x + a = q.1 := by dsimp [x, a]; ring
  have qy : y + b = q.2 := by dsimp [y, b]; ring
  have rx : x + c = r.1 := by dsimp [x, c]; ring
  have ry : y + d = r.2 := by dsimp [y, d]; ring
  have hpi : (p.1 : ℤ) + p.2 < (4 : ℤ) ^ depth := by exact_mod_cast hp
  have hqi : (q.1 : ℤ) + q.2 < (4 : ℤ) ^ depth := by exact_mod_cast hq
  have hri : (r.1 : ℤ) + r.2 < (4 : ℤ) ^ depth := by exact_mod_cast hr
  rcases lattice_det a b c d hN₁ hN₂ with h | h
  · obtain ⟨hcx, hdy⟩ := lattice_positive_rotation a b c d ha₀ hN₁ hN₂ h
    have hq' : layeredColor depth x y = layeredColor depth (x + a) (y + b) := by
      simpa only [qx, qy] using h₃
    have hr' : layeredColor depth x y = layeredColor depth (x - b) (y + a + b) := by
      rw [show x - b = x + c by omega, show y + a + b = y + d by omega, rx, ry]
      exact h₄
    have hzero := layeredColor_rotation depth x y a b
      (by dsimp [a]; omega) (by dsimp [b]; omega) hq' hr'
    exact ha₀.elim (fun ha => ha hzero.1) (fun hb => hb hzero.2)
  · have hN₂' : latticeNorm (a - c) (b - d) = latticeNorm c d := by
      rw [hN₁, ← hN₂]
      unfold latticeNorm
      ring
    have hdet' : c * b - d * a = latticeNorm c d := by
      rw [hN₁]
      linear_combination -h
    obtain ⟨hax, hby⟩ := lattice_positive_rotation c d a b hc₀ hN₁.symm hN₂' hdet'
    have hr' : layeredColor depth x y = layeredColor depth (x + c) (y + d) := by
      simpa only [rx, ry] using h₄
    have hq' : layeredColor depth x y = layeredColor depth (x - d) (y + c + d) := by
      rw [show x - d = x + a by omega, show y + c + d = y + b by omega, qx, qy]
      exact h₃
    have hzero := layeredColor_rotation depth x y c d
      (by dsimp [c]; omega) (by dsimp [d]; omega) hr' hq'
    exact hc₀.elim (fun hc => hc hzero.1) (fun hd => hd hzero.2)

private def palettes (n : ℕ) : Set ℕ :=
  {k | ∃ color : {p : ℕ × ℕ // p.1 + p.2 < n} → Fin k,
    ∀ p q r, p ≠ q → p ≠ r → q ≠ r →
      squaredDistance p.val q.val = squaredDistance p.val r.val →
      squaredDistance p.val q.val = squaredDistance q.val r.val →
      ¬ (color p = color q ∧ color p = color r)}

private theorem palettes_mem (n depth : ℕ) (hn : n ≤ 4 ^ depth) :
    3 ^ depth ∈ palettes n := by
  refine ⟨fun p => ⟨layeredColor depth p.val.1 p.val.2, layeredColor_lt depth _ _⟩, ?_⟩
  intro p q r hpq hpr _ h₁ h₂ hcolors
  exact layeredColor_proper depth p.val q.val r.val
    (p.property.trans_le hn) (q.property.trans_le hn) (r.property.trans_le hn)
    (fun h => hpq (Subtype.ext h)) (fun h => hpr (Subtype.ext h))
    h₁ h₂ (congrArg Fin.val hcolors.1) (congrArg Fin.val hcolors.2)

open Filter

theorem wishpool_solution : wishpool_target_prop := by
  change ∃ f : ℕ → ℕ, (∀ n : ℕ, 0 < n → IsLeast (palettes n) (f n)) ∧
    Tendsto (fun n : ℕ => (f (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0)
  classical
  have palette_exists (n : ℕ) : ∃ k : ℕ, k ∈ palettes n :=
    ⟨3 ^ (Nat.log 4 n + 1), palettes_mem n (Nat.log 4 n + 1)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 4) n).le⟩
  let f (n : ℕ) := Nat.find (palette_exists n)
  have least (n : ℕ) : IsLeast (palettes n) (f n) :=
    ⟨Nat.find_spec (palette_exists n), fun _ hk => Nat.find_min' (palette_exists n) hk⟩
  refine ⟨f, fun n _ => least n, ?_⟩
  let depth (n : ℕ) := Nat.log 4 (n + 1)
  have hdepth : Tendsto depth atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop ((4 : ℕ) ^ k)] with n hn
    exact Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_succ n))
  have hpow : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hupper : Tendsto (fun n => 3 * (3 / 4 : ℝ) ^ depth n) atTop (nhds 0) := by
    simpa using (hpow.comp hdepth).const_mul 3
  apply squeeze_zero (fun n => by positivity) (fun n => ?_) hupper
  have hcount : f (n + 1) ≤ 3 ^ (depth n + 1) :=
    (least (n + 1)).2 (palettes_mem (n + 1) (depth n + 1)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n + 1)).le)
  have hcount' : (f (n + 1) : ℝ) ≤ (3 : ℝ) ^ (depth n + 1) := by exact_mod_cast hcount
  have hsize : (4 : ℝ) ^ depth n ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 4 (Nat.succ_ne_zero n)
  calc
    _ ≤ (3 : ℝ) ^ (depth n + 1) / ((n + 1 : ℕ) : ℝ) := by gcongr
    _ ≤ (3 : ℝ) ^ (depth n + 1) / (4 : ℝ) ^ depth n := by gcongr
    _ = 3 * (3 / 4 : ℝ) ^ depth n := by rw [div_pow, pow_succ]; ring
