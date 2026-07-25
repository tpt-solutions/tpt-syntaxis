# tpt-syntaxis-extract

Data pipeline: AST parsing, Mathlib data extraction, and proof trajectory mining.

Scans Mathlib for `sorry` statements, extracts theorem contexts, builds the `MathlibIndex` for significance filtering, and outputs JSONL for LLM fine-tuning.

## License

MIT OR Apache-2.0
