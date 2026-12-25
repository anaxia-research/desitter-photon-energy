# Photon energy in de Sitter space

Lean 4 / Mathlib formalization accompanying the paper on photons, dark energy and the de Sitter energy of electromagnetic radiation (Thakur, Bhattacharjee, Frederick; version 2 of Preprints 202309.2086).

## Results formalized

| Statement | Lean theorem |
|---|---|
| Dominant energy for the Maxwell field, `|E×B| ≤ (|E|²+|B|²)/2` | `poynting_sq_le` |
| Flux through null directions is nonnegative, `ε − n·S ≥ 0` | `null_flux_nonneg` |
| Killing energy density is nonnegative inside the cosmological horizon | `regionI_density_nonneg` |
| Killing energy density takes negative values beyond the horizon | `regionII_negative` |
| Trace of the Maxwell stress equals the energy density (conservation law) | `stress_trace` |
| Sources inside the horizon reach the past horizon only at negative advanced time | `advanced_time_neg` |
| Weighted energy `∫(−v)|e|²` is nonnegative without radiation at `v > 0` | `weighted_energy_nonneg`, `weighted_sum_nonneg` |
| Weighted energy is unbounded below otherwise | `pulse_energy`, `unbounded_below` |
| Constraint at future infinity gives a purely outgoing plane wave | `outgoing_of_constraint` |
| Cosmological redshift and conservation of a photon's de Sitter energy | `one_add_HR`, `killing_energy_conserved` |
| Incoming photons beyond the horizon have negative de Sitter energy | `incoming_negative` |

## Build

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` prints the axioms of every main theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## License

MIT, see `LICENSE`.
