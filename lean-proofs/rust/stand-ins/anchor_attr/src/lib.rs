//! STAND-IN for Anchor's `#[account]`, `#[error_code]`, `#[event]` attributes and
//! `#[derive(Accounts)]` (hand-written, no deps).
//! They matter to verification only as far as listed in docs/gap-report.md:
//! - `#[account]` adds nothing (the real one adds serialisation, owner checks and a discriminator,
//!   none of which the maths helpers use).
//! - `#[error_code]` removes the `#[msg(..)]` labels, derives Clone/Copy/Debug, and adds
//!   `impl From<Enum> for anchor_lang::error::Error` (so `?` converts the error, as in Anchor).
use proc_macro::{Delimiter, Group, Ident, Spacing, Span, TokenStream, TokenTree};

/// `#[event]`: no-op (events are only logged; they never touch account state).
#[proc_macro_attribute]
pub fn event(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// `#[derive(Accounts)]`: generates only the `<Name>Bumps` struct (one `u8` per account field)
/// and `impl anchor_lang::Bumps`, so `ctx.bumps.<field>` reads as in Anchor (the real one has a
/// field only for accounts with a `bump` constraint; extra fields are never read). It does NOT
/// generate account loading or the `#[account(...)]` constraint checks (seeds, signer, mut,
/// `constraint = ...`). Those checks decide WHO may call and WHICH accounts are passed; they are
/// not modelled, and every theorem about a handler is stated for whatever accounts it is given.
#[proc_macro_derive(Accounts, attributes(account, instruction))]
pub fn derive_accounts(item: TokenStream) -> TokenStream {
    let toks: Vec<TokenTree> = item.into_iter().collect();
    let mut name: Option<String> = None;
    let mut body: Option<TokenStream> = None;
    let mut i = 0;
    while i < toks.len() {
        if let TokenTree::Ident(id) = &toks[i] {
            if id.to_string() == "struct" {
                if let Some(TokenTree::Ident(n)) = toks.get(i + 1) {
                    name = Some(n.to_string());
                }
            }
        }
        if let TokenTree::Group(g) = &toks[i] {
            if g.delimiter() == Delimiter::Brace {
                body = Some(g.stream());
            }
        }
        i += 1;
    }
    let (name, body) = match (name, body) {
        (Some(n), Some(b)) => (n, b),
        _ => return TokenStream::new(),
    };
    // Field names: the identifier before each top-level `:` (outside `<...>` and attributes).
    let ft: Vec<TokenTree> = body.into_iter().collect();
    let mut fields: Vec<String> = Vec::new();
    let mut depth: i32 = 0;
    let mut expect_name = true;
    let mut last_ident: Option<String> = None;
    for t in ft.iter() {
        match t {
            TokenTree::Punct(p) => {
                let c = p.as_char();
                if c == '<' {
                    depth += 1;
                } else if c == '>' {
                    depth -= 1;
                } else if c == ':' && depth == 0 && expect_name && p.spacing() == Spacing::Alone {
                    if let Some(n) = last_ident.take() {
                        fields.push(n);
                    }
                    expect_name = false;
                } else if c == ',' && depth == 0 {
                    expect_name = true;
                }
            }
            TokenTree::Ident(id) => {
                if expect_name {
                    last_ident = Some(id.to_string());
                }
            }
            _ => {}
        }
    }
    let mut out = format!("#[derive(Default)] pub struct {}Bumps {{", name);
    for f in &fields {
        out.push_str(&format!(" pub {}: u8,", f));
    }
    out.push_str(" }");
    out.push_str(&format!(
        " impl<'info> ::anchor_lang::Bumps for {}<'info> {{ type Bumps = {}Bumps; }}",
        name, name
    ));
    out.parse().unwrap()
}

#[proc_macro_attribute]
pub fn account(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

fn strip_msg(body: TokenStream) -> TokenStream {
    let toks: Vec<TokenTree> = body.into_iter().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if let TokenTree::Punct(p) = &toks[i] {
            if p.as_char() == '#' && p.spacing() == Spacing::Alone {
                if let Some(TokenTree::Group(g)) = toks.get(i + 1) {
                    if g.delimiter() == Delimiter::Bracket {
                        if let Some(TokenTree::Ident(id)) = g.stream().into_iter().next() {
                            if id.to_string() == "msg" {
                                i += 2;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        out.push(toks[i].clone());
        i += 1;
    }
    out.into_iter().collect()
}

#[proc_macro_attribute]
pub fn error_code(_attr: TokenStream, item: TokenStream) -> TokenStream {
    let mut name: Option<Ident> = None;
    let mut saw_enum = false;
    let mut out: Vec<TokenTree> = Vec::new();
    for t in item {
        match &t {
            TokenTree::Ident(id) if saw_enum && name.is_none() => name = Some(id.clone()),
            TokenTree::Ident(id) if id.to_string() == "enum" => saw_enum = true,
            _ => {}
        }
        if let TokenTree::Group(g) = &t {
            if g.delimiter() == Delimiter::Brace && name.is_some() {
                let mut ng = Group::new(Delimiter::Brace, strip_msg(g.stream()));
                ng.set_span(g.span());
                out.push(TokenTree::Group(ng));
                continue;
            }
        }
        out.push(t);
    }
    let name = name.expect("error_code stand-in: no enum name").to_string();
    let derive: TokenStream = "#[derive(Clone, Copy, Debug)]".parse().unwrap();
    let from: TokenStream = format!(
        "impl ::core::convert::From<{name}> for ::anchor_lang::error::Error {{ \
           fn from(_e: {name}) -> Self {{ ::anchor_lang::error::Error }} }}"
    )
    .parse()
    .unwrap();
    let _ = Span::call_site();
    let mut ts = derive;
    ts.extend(out);
    ts.extend(from);
    ts
}

/// AMM crate: `#[derive(InitSpace)]`, `AnchorSerialize`, `AnchorDeserialize` add nothing the
/// handlers use (space and Borsh encoding are Anchor plumbing outside the model).
#[proc_macro_derive(InitSpace)]
pub fn derive_init_space(_item: TokenStream) -> TokenStream {
    TokenStream::new()
}
#[proc_macro_derive(AnchorSerialize)]
pub fn derive_anchor_serialize(_item: TokenStream) -> TokenStream {
    TokenStream::new()
}
#[proc_macro_derive(AnchorDeserialize)]
pub fn derive_anchor_deserialize(_item: TokenStream) -> TokenStream {
    TokenStream::new()
}
