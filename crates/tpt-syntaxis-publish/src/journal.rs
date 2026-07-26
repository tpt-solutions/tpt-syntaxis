use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Journal {
    JFR,  // Journal of Formalized Reasoning
    LMCS, // Logical Methods in Computer Science
    JAR,  // Journal of Automated Reasoning
}

pub struct JournalFormatter;

impl Default for JournalFormatter {
    fn default() -> Self {
        Self::new()
    }
}

impl JournalFormatter {
    pub fn new() -> Self {
        Self
    }

    pub fn format_manuscript(
        &self,
        journal: &Journal,
        title: &str,
        authors: &[String],
        abstract_text: &str,
        content: &str,
    ) -> String {
        match journal {
            Journal::JFR => self.format_jfr(title, authors, abstract_text, content),
            Journal::LMCS => self.format_lmcs(title, authors, abstract_text, content),
            Journal::JAR => self.format_jar(title, authors, abstract_text, content),
        }
    }

    fn format_jfr(
        &self,
        title: &str,
        authors: &[String],
        abstract_text: &str,
        content: &str,
    ) -> String {
        let authors_str = authors.join(", ");
        format!(
            r#"% JFR Format
\documentclass[12pt]{{article}}
\usepackage{{jfr}}

\title{{{title}}}
\author{{{authors_str}}}

\begin{{abstract}}
{abstract_text}
\end{{abstract}}

\section{{Introduction}}

This work presents theorems discovered and verified by TPT Syntaxis.

\section{{Results}}

{content}

\section{{Conclusion}}

All proofs have been machine-verified by the Lean 4 kernel.

\end{{document}}"#,
        )
    }

    fn format_lmcs(
        &self,
        title: &str,
        authors: &[String],
        abstract_text: &str,
        content: &str,
    ) -> String {
        let authors_str = authors.join(", ");
        format!(
            r#"% LMCS Format
\documentclass[env]{{
llncs}}

\title{{{title}}}
\author{{{authors_str}}}

\begin{{abstract}}
{abstract_text}
\end{{abstract}}

\section{{Introduction}}

Automated mathematical discovery using formal verification.

\section{{Main Results}}

{content}

\end{{document}}"#,
        )
    }

    fn format_jar(
        &self,
        title: &str,
        authors: &[String],
        abstract_text: &str,
        content: &str,
    ) -> String {
        let authors_str = authors.join(", ");
        format!(
            r#"% JAR Format
\documentclass[12pt]{{article}}
\usepackage{{jar}}

\title{{{title}}}
\author{{{authors_str}}}

\begin{{abstract}}
{abstract_text}
\end{{abstract}}

\section{{Introduction}}

AI-optional theorem proving and discovery.

\section{{Method and Results}}

{content}

\end{{document}}"#,
        )
    }
}
