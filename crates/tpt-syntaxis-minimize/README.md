# tpt-syntaxis-minimize

Proof compression: parse, window-replace, and verify tactic proofs.

Takes raw discovered proofs and compresses them by trying powerful tactics (`simp`, `omega`, `linarith`, `ring`, `norm_num`) over N-step windows, verifying each replacement via the Lean bridge.

## License

MIT OR Apache-2.0
