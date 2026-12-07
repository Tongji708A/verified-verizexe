# Verified VeriZexe Universal-Setup Decentralized Private Computation in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-verizexe/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-verizexe/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *VeriZexe: Decentralized Private Computation with Universal Setup* by Tiancheng Xie, Yupeng Zhang, and Dawn Song (ACM CCS 2023, pp. 2590–2604 / [IACR ePrint 2022/802](https://eprint.iacr.org/2022/802)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **VeriZexe** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Coupled Birth/Death DPC Lifecycle (`DeathBirthRecordInvariant.lean`)**: Formalizes Zexe/VeriZexe's dual-predicate record lifecycle where every transaction simultaneously proves `φ_death` of all consumed records and `φ_birth` of all created records.
- **Deferred Accumulation Out of Inner Circuits (`AccumulatedUniversalVerifier.lean`)**: Proves that accumulating `m` inner predicate verifier instances into `acc_new` and checking `Decide(acc_new)` outside the inner circuit is sound iff every folded instance is valid (modulo binding).
- **Lookup-Assisted Hash Decomposition (`LookupAssistedHashGadget.lean`)**: Proves bijective base-`2^w` chunk lookup decomposition preserving full `w · k`-bit word injectivity in `k` lookup gates instead of `w · k` Boolean gates.
- **Cross-Asset Isolation & Supply Conservation (`VeriZexeSoundnessExtractor.lean`)**: Exhibits a counterfeit-asset minting forgery if `cm` binds `φ_death` without `φ_birth` (allowing an attacker to birth fake tokens carrying a genuine asset's `φ_death`!), and proves custom-asset conservation when both predicates are commitment-bound!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| DPC record commitment `cm = Comm(φ_birth, φ_death, payload, ρ, r)` and nullifier `sn = PRF(sk, ρ)` predicate coupling | `custom_token_conservation_predicate`, `chained_dpc_preserves_asset_amount`, `commitment_binding_locks_both_predicates`, `nullifier_prevents_record_reuse`, `dummy_zero_record_bypass_safe` | [`DeathBirthRecordInvariant.lean`](VerifiedVeriZexe/DeathBirthRecordInvariant.lean) |
| VeriZexe's deferred cycle-of-curves accumulation removing non-native scalar multiplications from inner predicate circuits | `foldInst_completeness`, `foldInst_two_steps_completeness`, `foldInst_two_challenge_extract`, `inner_circuit_avoids_decide_cost`, `unchecked_final_accumulator_counterexample` | [`AccumulatedUniversalVerifier.lean`](VerifiedVeriZexe/AccumulatedUniversalVerifier.lean) |
| Chunked lookup-table algebraic S-box/hash decomposition reducing PlonK gate count | `reconstruct2_bounded`, `reconstruct4_bounded`, `reconstruct2_injective`, `reconstruct4_injective`, `lookup_gates_beat_boolean_gates`, `missing_table_bound_overflow_collision` | [`LookupAssistedHashGadget.lean`](VerifiedVeriZexe/LookupAssistedHashGadget.lean) |
| Unbound `φ_birth` / `φ_death` cross-asset minting counterexample and global custom-asset supply conservation theorem | `unbound_birth_vk_counterfeit_mint_attack`, `full_comm_blocks_birth_vk_substitution`, `inductive_asset_conservation_over_ledger`, `nonunit_challenge_diff_obstruction` | [`VeriZexeSoundnessExtractor.lean`](VerifiedVeriZexe/VeriZexeSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Counterfeit Asset Minting When `cm` Binds Only `φ_death` Without `φ_birth` ([`VeriZexeSoundnessExtractor.lean`](VerifiedVeriZexe/VeriZexeSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If a record commitment `cm` commits to `(φ_death, payload)` while omitting `φ_birth`, a malicious transaction uses a trivial permissive `φ_birth' = true` to mint unbacked records carrying an honest token's `φ_death`, which later spend indistinguishable from genuine tokens!
   - **Our Solution**: We formalize this counterfeit-minting witness and prove inductively that binding `(φ_birth, φ_death)` inside `cm` preserves every asset's custom invariant across arbitrarily long transaction chains.
2. **Unchecked Final Accumulator `Decide(acc)` Bypass ([`AccumulatedUniversalVerifier.lean`](VerifiedVeriZexe/AccumulatedUniversalVerifier.lean))**:
   - **Open Problem During Verification**: Accumulation folds `acc_old + r · inst = acc_new` purely algebraically; omitting the outer ledger `Decide(acc_new)` accepts invalid predicate witnesses!
   - **Our Solution**: We prove two-challenge extraction reducing `Decide(acc_new)` to validity of both `acc_old` and every folded predicate instance.

## Scope

This repository mechanizes birth/death DPC record invariants, deferred universal-setup accumulation, chunked lookup hashing, and cross-asset supply conservation of VeriZexe.

## Axiom Audit

[`VerifiedVeriZexe/Audit/Axioms.lean`](VerifiedVeriZexe/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedVeriZexe/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_verizexe,
  author       = {Xu, Hao},
  title        = {{Verified VeriZexe}: A {Lean~4} Formalization of Birth/Death Predicate Binding, Deferred Accumulation Verification, Lookup-Assisted Hashing, and Cross-Asset Isolation},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-verizexe}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *VeriZexe: Decentralized Private Computation with Universal Setup* by Tiancheng Xie, Yupeng Zhang, and Dawn Song (ACM CCS 2023, pp. 2590–2604 / [IACR ePrint 2022/802](https://eprint.iacr.org/2022/802)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
